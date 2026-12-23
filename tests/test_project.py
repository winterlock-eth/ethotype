"""Small offline checks for the project format and IPFS boundaries."""
from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from ethotype import catalog, cli, ipfs, project, property_dag

TERM = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n"


class Project(unittest.TestCase):
    def setUp(self):
        old = Path.cwd()
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.addCleanup(os.chdir, old)
        os.chdir(folder.name)
        self.enterContext(patch.dict(os.environ, XDG_CACHE_HOME=str(Path(folder.name) / "cache"), ETHOTYPE_NO_CACHE="0"))
        self.enterContext(patch.object(project, "_built", set()))
        with redirect_stdout(StringIO()):
            project.init()

    def fixture(self, build=None):
        # The integration flow compiles real Lean projects. Mock only compilation here.
        def compile_term(args, **kw):
            Path(args[-1]).write_bytes(TERM)
            return cli.subprocess.CompletedProcess(args, 0)
        with patch.object(cli.subprocess, "run", side_effect=compile_term), redirect_stderr(StringIO()):
            return (build or project.build)()

    def test_scaffold_and_source_boundaries(self):
        path = Path("SizeLimit.lean")
        original = path.read_bytes()
        self.assertIn(b"import Bytecode", original)
        self.assertNotIn(b"ExitModel", original)
        with self.assertRaises(ValueError):
            project.init()
        self.assertEqual(original, path.read_bytes())
        for source in ("../Wrong.lean", "/etc/passwd", "Wrong.txt", "Missing.lean"):
            catalog.FILE.write_text(f'[properties]\nx = "{source}"\n')
            with self.assertRaises(ValueError):
                project.inputs()
        Path("Link.lean").symlink_to(path)
        catalog.FILE.write_text('[properties]\nx = "Link.lean"\n')
        with self.assertRaises(ValueError):
            project.inputs()

    def test_only_own_builds_count(self):
        # A project from somewhere else can bring a build file with other rules than its sources.
        self.fixture()
        project._built.clear()
        self.assertEqual(project.read(), {"size-limit": TERM})
        with patch.dict(os.environ, ETHOTYPE_NO_CACHE="1"), self.assertRaisesRegex(project.Outdated, "somewhere else"):
            project.read()
        data = json.loads(project.BUILD.read_bytes())
        data["terms"]["size-limit"] = TERM.decode().replace("True", "False")
        data["catalog"] = project.snapshot({"size-limit": data["terms"]["size-limit"].encode()})
        project.BUILD.write_bytes(catalog.canonical(data))
        with self.assertRaisesRegex(project.Outdated, "somewhere else"):
            project.read()
        real = project.build
        with patch.object(project, "build", side_effect=lambda **_: self.fixture(real)) as build:
            self.assertEqual(project.current(lambda: None), {"size-limit": TERM})
            build.assert_called_once_with(quiet=True)

    def test_stale_and_modified_artifacts(self):
        key = self.fixture()
        terms = project.read()
        self.assertEqual(key, project.snapshot(terms))
        self.assertEqual(cli.listing(None).entries, project.entries(terms))
        self.assertEqual(cli.resolve("size-limit")[1], TERM)
        data = json.loads(project.BUILD.read_bytes())
        data["terms"]["size-limit"] += "c True\n"
        project.BUILD.write_text(json.dumps(data))
        with self.assertRaises(ValueError):
            project.read()
        self.fixture()
        Path("SizeLimit.lean").write_text("-- changed\n")
        with self.assertRaisesRegex(ValueError, "changed"):
            project.read()

    def test_offline_listing_and_inspection(self):
        self.fixture()
        with patch.object(ipfs, "_run", side_effect=AssertionError("unexpected IPFS access")):
            out = StringIO()
            with patch("sys.argv", ["ethotype", "list", "--json"]), redirect_stdout(out):
                self.assertEqual(cli.main(), 0)
            self.assertEqual(json.loads(out.getvalue()), project.entries(project.read()))
            out = StringIO()
            progress = StringIO()

            def render(mode, rule):
                self.assertIn("with Lean", progress.getvalue())
                self.assertIn("ethotype check size-limit", out.getvalue())
                return "fun _ => True"

            with patch("sys.argv", ["ethotype", "show", "size-limit"]), redirect_stdout(out), \
                    redirect_stderr(progress), patch.object(cli, "lean", side_effect=render) as inspect:
                self.assertEqual(cli.main(), 0)
                inspect.assert_called_once_with("inspect", TERM)
            self.assertIn("fun _ => True", out.getvalue())

    def test_failures_before_any_upload(self):
        key = self.fixture()
        source = project.described(project.read())
        cid = source.entries["size-limit"]
        with patch.object(ipfs, "put") as put, patch.object(cli, "lean", side_effect=ValueError) as lean:
            with self.assertRaisesRegex(ValueError, "reviewed"):
                cli.publish_catalog(source, {cid: TERM}, None, "wrong")
            lean.assert_not_called()
            with self.assertRaises(ValueError):
                cli.publish_catalog(source, {cid: TERM}, None, key)
            lean.assert_called_once_with("inspect", TERM)
            put.assert_not_called()

    def test_immutable_links(self):
        raw = property_dag.predicate(TERM)
        key = ipfs.cid(raw, ipfs.DAG)
        with patch.object(ipfs, "get", side_effect=[raw, TERM]):
            self.assertEqual(property_dag.fetch(key), TERM)
        for bad in (raw[:-1], raw + b'!', raw.replace(b"predicate", b"untrusted"),
                    raw.replace(b"model", b"Model"), raw[:-36] + bytes(36)):
            with patch.object(ipfs, "get", return_value=bad) as get, self.assertRaises(ValueError):
                property_dag.fetch(ipfs.cid(bad, ipfs.DAG))
            get.assert_called_once()
        with patch.object(ipfs, "get", side_effect=[raw, TERM + b"c True\n"]), self.assertRaises(ValueError):
            property_dag.fetch(key)
        with self.assertRaises(ValueError):
            property_dag.predicate(TERM * 10000)

    def test_one_identity_from_build_to_publication(self):
        snapshot = self.fixture()
        key = project.entries(project.read())["size-limit"]

        def run(*args):
            out = StringIO()
            with patch("sys.argv", ["ethotype", *args]), redirect_stdout(out), redirect_stderr(StringIO()):
                self.assertEqual(cli.main(), 0)
            return out.getvalue().strip()

        with patch.object(ipfs, "require_publisher"), patch.object(cli, "lean"), \
                patch.object(ipfs, "put", side_effect=ipfs.cid) as put:
            with self.assertRaises(ValueError):
                run("id", "48")
            with self.assertRaises(ValueError):
                run("publish", "property", "48")
            with self.assertRaises(SystemExit) as exc:
                run("publish", "proof", key, "runtime.hex")
            self.assertEqual(exc.exception.code, 64)
            self.assertEqual(run("id", "size-limit"), key)
            put.assert_not_called()
            self.assertEqual(run("publish", "property", "size-limit"), key)
            put.assert_any_call(property_dag.predicate(TERM), ipfs.DAG)
            put.reset_mock()
            self.assertEqual(run("publish", "--expect", snapshot), snapshot)
            put.assert_any_call(property_dag.predicate(TERM), ipfs.DAG)

    def test_renaming_a_rule_only_changes_the_catalog(self):
        old = {"first": TERM}
        new = {"renamed": TERM}
        self.assertEqual(project.entries(old)["first"], project.entries(new)["renamed"])
        self.assertNotEqual(project.snapshot(old), project.snapshot(new))

    def test_input_order_is_part_of_property_and_cache(self):
        names = ["storage:0", "wallet:owner"]
        catalog.FILE.write_text('[properties]\nowner = { file = "SizeLimit.lean", '
                                'inputs = ["storage:0", "wallet:owner"] }\n')
        # Both inputs have the same type. The source order must still be bound.
        def compile_term(args, **kw):
            self.assertEqual(args[-2:], names)
            Path(args[-3]).write_bytes(b"predicate-v1 storage:0 wallet:owner\n" + TERM.split(b"\n", 1)[1])
            return cli.subprocess.CompletedProcess(args, 0)
        self.assertTrue(project.authored())
        with patch.object(cli.subprocess, "run", side_effect=compile_term), redirect_stderr(StringIO()):
            project.build()
        terms = project.read()
        changed = {"owner": terms["owner"].replace(b"storage:0 wallet:owner", b"wallet:owner storage:0")}
        self.assertNotEqual(project.entries(terms), project.entries(changed))
        obj = json.loads(project.BUILD.read_bytes())
        obj["terms"]["owner"] = changed["owner"].decode()
        obj["catalog"] = project.snapshot(changed)
        project.BUILD.write_text(json.dumps(obj))
        project._remember(project.BUILD.read_bytes())
        with self.assertRaisesRegex(ValueError, "Inconsistent predicate inputs"):
            project.read()

    def test_malformed_input_recipe_before_compilation(self):
        for spec in ['inputs = ["storage:-1"]', 'inputs = "wallet:a"', 'extra = 1',
                     'inputs = ["wallet:a", "wallet:a"]', 'inputs = ["rpc:call"]']:
            catalog.FILE.write_text('[properties]\nowner = { file = "SizeLimit.lean", ' + spec + ' }\n')
            with patch.object(cli.subprocess, "run") as compiler, self.assertRaises(ValueError):
                project.build()
            compiler.assert_not_called()
