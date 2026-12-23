"""A rule that brings its own Lean definitions, from the project to IPFS and into a saved copy."""
from contextlib import chdir, redirect_stderr, redirect_stdout
from io import StringIO
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import zlib

from ethotype import bundle, catalog, cli, composition, identity, ipfs, models, project, property_dag, verifier

TERM = b"predicate-v1\nc Demo.Code\nc Own.fact\nl 0 1\n"
TEXT = b'{"meta":{"format":{"version":"3.1.0"}}}\n'
BLOCK = zlib.compress(TEXT, 9)


def pack(count):
    return zlib.compress(b"x" * count, 9)


class Models(unittest.TestCase):
    def setUp(self):
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(chdir(self.home))
        self.enterContext(patch.dict(os.environ, XDG_CACHE_HOME=str(self.home / "cache")))
        self.rule = models.pin(TERM, (BLOCK,))
        self.key = identity.property_id(self.rule)
        self.blocks = {}
        self.enterContext(patch.object(ipfs, "get", side_effect=self.get))
        self.enterContext(patch.object(ipfs, "put", side_effect=self.put))

    def get(self, key, limit=ipfs.MAX_BLOCK):
        if len(self.blocks[key]) > limit:
            raise ValueError("too large")
        return self.blocks[key]

    def put(self, data, codec=ipfs.RAW):
        key = ipfs.cid(data, codec)
        self.blocks[key] = data
        return key

    def publish(self, rule):
        property_dag.publish_definitions({models.select(rule)})
        self.put(bytes(rule))
        return self.put(property_dag.predicate(rule), ipfs.DAG)

    def test_the_cid_covers_the_definitions(self):
        self.assertEqual(self.rule, TERM)
        self.assertNotEqual(self.key, identity.property_id(TERM))
        self.assertNotEqual(self.key, identity.property_id(models.pin(TERM, (zlib.compress(TEXT * 2),))))
        # A copy of an installed model is that model.
        for model in models.INSTALLED:
            blocks = [(identity.ROOT / "lean" / model.directory / f"{name}.zlib").read_bytes() for name, _, _ in model.parts]
            same = models.pin(TERM, blocks)
            self.assertIs(type(same), bytes)

    def test_publish_and_fetch(self):
        for blocks in ((BLOCK,), (BLOCK, zlib.compress(b"{}\n"))):
            with self.subTest(blocks=len(blocks)):
                rule = models.pin(TERM, blocks)
                key = self.publish(rule)
                self.assertEqual(key, identity.property_id(rule))
                found = property_dag.fetch(key)
                self.assertEqual(found, TERM)
                self.assertEqual(models.select(found), models.select(rule))
                self.assertEqual(property_dag.definitions(key), b"".join(map(zlib.decompress, blocks)))
        self.assertEqual(models.stage(TERM, self.home), [])
        flag, path = models.stage(rule, self.home)
        self.assertEqual((flag, path.read_bytes()), ("--model", TEXT + b"{}\n"))

    def test_refuse_changed_definitions(self):
        self.publish(self.rule)
        model = models.select(self.rule)
        manifest = identity.index(model)
        link = identity.link(model.parts[0][1])
        self.assertIn(link, manifest)
        for bad in (manifest + b"!", manifest[:-1], manifest.replace(b"model", b"tail!"), manifest.replace(b"pcc-", b"PCC-"),
                    b"\xa3" + manifest[1:], b"", manifest.replace(link, bytes(len(link)))):
            key = self.put(bad, ipfs.DAG)
            raw = b"\xa2\x65model" + identity.link(key) + b"\x69predicate" + identity.link(ipfs.cid(TERM))
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                property_dag.fetch(self.put(raw, ipfs.DAG))
        # Other bytes under the right name change the CID of the model.
        self.blocks[model.parts[0][1]] = zlib.compress(TEXT * 2)
        with self.assertRaisesRegex(ValueError, "Mismatched"):
            property_dag.fetch(self.key)

    def test_bounded_decompression(self):
        limit = models.MAX_DEFINITIONS
        self.assertEqual(len(models.unpack(pack(limit))), limit)
        for blocks in ((pack(limit + 1),), (pack(limit), pack(1)), (BLOCK + b"!",), (BLOCK[:-1],), (pack(0),),
                       (), (BLOCK,) * 3):
            with self.subTest(sizes=[len(b) for b in blocks]), self.assertRaises((ValueError, zlib.error)):
                models.pin(TERM, blocks)

    def test_the_checker_receives_the_definitions(self):
        def check(command, **kw):
            action = command.index("verify")
            self.assertEqual(command[1], "--model")
            self.assertEqual(Path(command[2]).read_bytes(), TEXT)
            self.assertEqual(Path(command[action + 1]).read_bytes(), TERM)
            return subprocess.CompletedProcess(command, 0, b"PASS\n")
        claim = verifier.Claim((0,), self.rule, zlib.compress(b"proof-v2 PASS 1 0\n"))
        with patch.object(subprocess, "run", side_effect=check), patch.object(verifier, "private_cache"):
            self.assertEqual(verifier.verify(self.key, (b"\0",), ((),), (claim,)), (0,))
            # The table alone is another rule.
            bare = verifier.Claim((0,), TERM, claim.proof)
            self.assertEqual(verifier.verify(self.key, (b"\0",), ((),), (bare,)), (2,))

    def test_saved_copy(self):
        folder = self.home / "copy"
        bundle.save(folder, "own", self.key, self.rule, "shown")
        saved = bundle.read(folder)["own"]
        self.assertEqual(identity.property_id(saved), self.key)
        with chdir(folder):
            self.assertEqual(bundle.definitions(saved), TEXT)
        block = folder / "model.zlib"
        self.assertEqual(block.read_bytes(), BLOCK)
        for damage in (lambda: (folder / "definitions.ndjson").write_bytes(TEXT + b"{}\n"),
                       lambda: block.write_bytes(zlib.compress(TEXT * 2)), block.unlink):
            damage()
            with self.assertRaises(ValueError):
                bundle.read(folder)
            (folder / "definitions.ndjson").write_bytes(TEXT)
            block.write_bytes(BLOCK)
        self.assertEqual(bundle.read(folder), {"own": TERM})

    def test_premises_stay_with_the_installed_model(self):
        with self.assertRaisesRegex(ValueError, "Bytecode"):
            composition.bind((), 0, self.rule)

    def test_project(self):
        plain = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n"
        catalog.FILE.write_text('model = "Own.lean"\n[properties]\nown = "Rule.lean"\nplain = "Plain.lean"\n')
        for name in ("Own", "Rule", "Plain"):
            Path(f"{name}.lean").write_text("import Bytecode\n")

        def compiler(command, **kw):
            args = list(map(str, command))
            if "--define" in args:
                Path(args[-1]).write_bytes(TEXT)
            else:
                self.assertEqual(args[args.index("--model") + 1], str(Path("Own.lean").absolute()))
                own = args[-2].endswith("Rule.lean")
                Path(args[-1]).write_bytes(TERM if own else plain)
                if own:
                    Path(args[-1] + ".model").touch()
            return subprocess.CompletedProcess(args, 0)

        with redirect_stderr(StringIO()), patch.object(subprocess, "run", side_effect=compiler):
            built = project.build()
        terms = project.read()
        self.assertEqual(project.entries(terms), {"own": self.key, "plain": identity.property_id(plain)})
        self.assertEqual(project.snapshot(terms), built)
        out = StringIO()
        with patch("sys.argv", ["ethotype", "id", "own"]), redirect_stdout(out), redirect_stderr(StringIO()):
            self.assertEqual(cli.main(), 0)
        self.assertEqual(out.getvalue().strip(), self.key)
        Path("Own.lean").write_text("import Bytecode\ndef more := 1\n")
        with self.assertRaisesRegex(ValueError, "build again"):
            project.read()
        for name in ("Target.lean", "Bytecode.lean", "PccMine.lean"):
            Path(name).write_text("")
            catalog.FILE.write_text(f'model = "{name}"\n[properties]\nown = "Rule.lean"\n')
            with self.assertRaisesRegex(ValueError, "Rename"):
                project.inputs()
        catalog.FILE.write_text('model = "../Own.lean"\n[properties]\nown = "Rule.lean"\n')
        with self.assertRaisesRegex(ValueError, "model must name"):
            project.inputs()

    def test_a_proof_needs_the_source_of_the_model(self):
        proof = Path("Proof.lean")
        proof.write_text("")
        with patch.object(cli.toolchain, "require"), self.assertRaisesRegex(ValueError, 'model = "NAME.lean"'):
            cli.lean("prove", self.rule, b"\0", trusted_source=proof)


if __name__ == "__main__":
    unittest.main()
