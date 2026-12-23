"""Saved property copies, including use from a minimal offline wallet."""
from contextlib import chdir, redirect_stderr, redirect_stdout
from io import StringIO
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from ethotype import bundle, catalog, cli, identity, ipfs, models, property_dag
from integration import install_wallet

TERM = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n"
KEY = "bafyreifmyqfk4cquo7gqnnu2ra3npnutxtheqsesujb6emsltnamim2u6q"
EXIT = (Path(__file__).resolve().parents[1] / "examples/quickstart/RightToExit.expr").read_bytes()
EXIT_KEY = "bafyreic747h3bqm26rrealdkcn2ioe3bqtqx7cflwf7qxm6qj2sywfv6q4"


class Bundle(unittest.TestCase):
    def setUp(self):
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(chdir(self.home))
        self.enterContext(patch.dict(os.environ, XDG_CACHE_HOME=str(self.home / "cache")))
        self.enterContext(patch.object(ipfs, "_run", side_effect=AssertionError("unexpected IPFS")))
        self.path = self.home / "my copy"

    def test_move_and_read_both_models(self):
        for name, key, rule, size in (("example", KEY, TERM, 371317),
                                      ("right-to-exit", EXIT_KEY, EXIT, 1298108)):
            with self.subTest(name=name):
                bundle.save(self.path, name, key, rule, "rendered by Lean")
                self.path.rename(name)
                with chdir(name):
                    self.assertTrue(bundle.saved())
                    self.assertEqual(catalog.local(), ({name: key}, {}))
                    self.assertEqual(bundle.read(), {name: rule})
                    self.assertEqual(Path("statement.txt").read_text(), "rendered by Lean\n")
                    self.assertEqual(Path("predicate.expr").read_bytes(), rule)
                    self.assertEqual(Path("property.cbor").read_bytes(), identity.predicate(rule))
                    self.assertEqual(len(bundle.definitions(rule)), size)
                    self.assertEqual(Path("definitions.ndjson").read_bytes(), bundle.definitions(rule))
                    # An edited rendering and arbitrary local Lean sources are never inputs.
                    Path("statement.txt").write_text("wrong")
                    Path("Model.lean").write_text("invalid")
                    self.assertEqual(bundle.read(), {name: rule})

    def test_copy_saved_by_the_preview_still_reads_offline(self):
        bundle.save(self.path, "example", KEY, TERM, "rendered by Lean")
        manifest = self.path / catalog.FILE
        manifest.write_text(manifest.read_text().replace("ethotype fetch", "pcc fetch"))
        self.assertEqual(bundle.read(self.path), {"example": TERM})

    def test_fetch_directory_and_reopen(self):
        def run(*args):
            output = StringIO()
            with patch("sys.argv", ["ethotype", *args]), redirect_stdout(output), redirect_stderr(StringIO()):
                self.assertEqual(cli.main(), 0)
            return output.getvalue()

        ref = "winterlock.app/right-to-exit"
        with patch.object(cli, "lean", return_value="Exit.Policy code 172800#256") as inspect:
            with patch.object(catalog, "lookup", return_value=EXIT_KEY), \
                    patch.object(property_dag, "fetch", return_value=EXIT), \
                    patch.object(property_dag, "definitions", return_value=bundle.definitions(EXIT)) as export:
                self.assertIn(EXIT_KEY, run("fetch", ref))
                inspect.assert_called_once_with("inspect", EXIT)
                export.assert_called_once_with(EXIT_KEY)
            with self.assertRaisesRegex(ValueError, "overwrite"):
                run("fetch", ref)
            with chdir("right-to-exit"):
                self.assertIn(EXIT_KEY, run("list"))
                self.assertEqual(run("id", "right-to-exit").strip(), EXIT_KEY)
                statement = Path("statement.txt").read_text()
                self.assertEqual(run("show", "right-to-exit"), statement)
                self.assertIn("Supply your own", statement)
                self.assertIn("contains only the rule", statement)
                for action in ("add", "update"):
                    with self.assertRaisesRegex(ValueError, "separate directory"):
                        run(action, ref, "--expect", EXIT_KEY)
                run("fetch", "right-to-exit", "--out", str(self.path))
                self.assertEqual(bundle.read(self.path), {"right-to-exit": EXIT})

    def test_ordinary_catalog_stays_ordinary(self):
        self.assertIsNone(bundle.read())
        catalog.FILE.write_text(f'[properties]\nx = "{KEY}"\n')
        Path("property.cbor").write_bytes(b"unrelated download")
        self.assertIsNone(bundle.read())

    def test_invalid_input_leaves_no_directory(self):
        for name, key, rule, data in [
            ("../x", KEY, TERM, None), ("x", EXIT_KEY, TERM, None),
            ("x", KEY, TERM, bundle.definitions(EXIT)), ("x", KEY, TERM, b"")
        ]:
            with self.assertRaises(ValueError):
                bundle.save(self.path, name, key, rule, "statement", data)
            self.assertFalse(self.path.exists())
        with patch.object(identity, "SOURCES", {"lean/lean-toolchain": "wrong"}), self.assertRaises(ValueError):
            bundle.save(self.path, "x", KEY, TERM, "statement")
        self.assertFalse(self.path.exists())

    def test_exclusive_destination_and_cleanup(self):
        self.path.mkdir()
        link = self.home / "link"
        link.symlink_to(self.path)
        existing = self.home / "file"
        existing.write_text("unchanged")
        for destination in (self.path, link, existing):
            with self.assertRaisesRegex(ValueError, "overwrite"):
                bundle.save(destination, "x", KEY, TERM, "statement")
        self.assertEqual(existing.read_text(), "unchanged")
        self.assertEqual(list(self.path.iterdir()), [])
        self.path.rmdir()
        with self.assertRaisesRegex(ValueError, "overwrite"):
            bundle.save(link, "x", KEY, TERM, "statement")
        original = Path.open

        def interrupted(path, *args, **kwargs):
            if path.name == "definitions.ndjson":
                raise OSError("disk full")
            return original(path, *args, **kwargs)

        with patch.object(Path, "open", interrupted), self.assertRaisesRegex(OSError, "disk full"):
            bundle.save(self.path, "x", KEY, TERM, "statement")
        self.assertFalse(self.path.exists())

    def test_reject_modified_missing_or_linked_files(self):
        bundle.save(self.path, "x", KEY, TERM, "statement")
        for filename in ("property.cbor", "predicate.expr", "definitions.ndjson", "ethotype.toml"):
            with self.subTest(filename=filename):
                target = self.path / filename
                original = target.read_bytes()
                if filename == "ethotype.toml":
                    target.write_bytes(original.replace(KEY.encode(), EXIT_KEY.encode()))
                else:
                    target.write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
                with self.assertRaises(ValueError):
                    bundle.read(self.path)
                target.unlink()
                if filename != "ethotype.toml":
                    with self.assertRaises(ValueError):
                        bundle.read(self.path)
                other = self.home / filename
                other.write_bytes(original)
                target.symlink_to(other)
                with self.assertRaises(ValueError):
                    bundle.read(self.path)
                target.unlink()
                target.write_bytes(original)
        (self.path / "predicate.expr").write_bytes(TERM + bytes(models.MAX_EXPR))
        with self.assertRaisesRegex(ValueError, "Oversized"):
            bundle.read(self.path)

    def test_minimal_wallet_has_no_model_blocks(self):
        wallet = install_wallet.install(self.home / "wallet")
        self.assertFalse(any(wallet.rglob("*.zlib")))
        self.assertNotIn("ethotype/bundle.py", install_wallet.VERIFIER)
        # Simulate the full export received from IPFS, then remove the transport.
        data = bundle.definitions(EXIT)
        with patch.object(identity, "ROOT", wallet / "ethotype"):
            bundle.save(self.path, "exit", EXIT_KEY, EXIT, "statement", definitions_data=data)
        script = """
import sys
sys.path.insert(0, sys.argv[1])
from ethotype import bundle, identity
rule = bundle.read()["exit"]
assert len(bundle.definitions(rule)) == 1298108
print(identity.property_id(rule))
"""
        output = subprocess.check_output([sys.executable, "-ISB", "-c", script, wallet],
                                         cwd=self.path, env={"PATH": ""}, text=True)
        self.assertEqual(output.strip(), EXIT_KEY)
        install_wallet.validate(wallet)
