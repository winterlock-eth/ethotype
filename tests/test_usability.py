"""Regression cases for browsing, saving and checking from a fresh directory."""
from contextlib import chdir, redirect_stderr, redirect_stdout
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import zlib

from ethotype import cache, catalog, cli, display, identity, ipfs, proving, verifier
from ethotype.lean import modules

TERM = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n"
KEY = identity.property_id(TERM)


class Terminal(StringIO):
    def isatty(self):
        return True


class Usability(unittest.TestCase):
    def setUp(self):
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(chdir(self.home))
        self.enterContext(redirect_stderr(StringIO()))
        self.enterContext(patch.object(ipfs, "_run", side_effect=AssertionError("unexpected IPFS access")))

    def invoke(self, *args, output=None):
        output = output or StringIO()
        with patch("sys.argv", ["ethotype", *args]), redirect_stdout(output):
            status = cli.main()
        return status, output.getvalue()

    def test_missing_local_project_and_untracked_update_do_not_wait(self):
        with patch.object(cli, "lean", side_effect=AssertionError("unexpected Lean job")), \
                patch.object(catalog, "lookup", side_effect=AssertionError("unexpected DNS lookup")):
            with patch.dict(os.environ, XDG_CACHE_HOME=str(self.home)):
                rc, output = self.invoke("list")
                self.assertEqual(rc, 0)
                self.assertIn("winterlock.app/right-to-exit", output)
                self.assertFalse(catalog.FILE.exists())
            with self.assertRaisesRegex(ValueError, "ethotype list DOMAIN"):
                self.invoke("outdated")
            with self.assertRaisesRegex(ValueError, "ethotype add"):
                self.invoke("update", "example.org/missing", "--expect", KEY)
            for target in ("absent.hex", "0x1234", "."):
                with self.assertRaisesRegex(ValueError, "neither a contract address nor a file"):
                    self.invoke("check", "example.org/missing", target)

    def test_local_proof_never_triggers_discovery(self):
        Path("one.hex").write_text("0x00")
        with self.assertRaises(SystemExit) as exc:
            self.invoke("check", "rule", "--runtime", "one.hex", "--proof", "")
        self.assertEqual(exc.exception.code, 64)
        Path("proof.pcc").write_bytes(b"example")
        for status in (0, 1, 2):
            with self.subTest(status=status), patch.object(cli, "local_terms", return_value={"rule": TERM}), \
                    patch.object(verifier, "verify", return_value=(status,)) as verify:
                rc, out = self.invoke("check", "rule", "--runtime", "one.hex",
                                      "--proof", "proof.pcc", "--json")
                self.assertEqual(rc, status)
                result = json.loads(out)
                self.assertEqual(result["property"], KEY)
                self.assertEqual(result["target"], "one.hex")
                self.assertEqual(result["verdict"], ("PASS", "FAIL", "UNKNOWN")[status])
                self.assertIn("checker", result)
                if status == 2:
                    self.assertIn("supplied", result["reason"])
                    self.assertNotIn("proof", result)
                else:
                    self.assertEqual(result["proof"], ipfs.cid(b"example"))
                verify.assert_called_once_with(KEY, (b"\x00",), ((),), (verifier.Claim((0,), TERM, b"example"),))

    def test_incomplete_check_reports_resolved_subject(self):
        Path("one.hex").write_text("0x00")
        with patch.object(cli, "local_terms", return_value={"rule": TERM}), \
                patch.object(cli.resolver, "observe", side_effect=ValueError("missing input")):
            rc, out = self.invoke("check", "rule", "--runtime", "one.hex", "--json")
        self.assertEqual(rc, 2)
        self.assertEqual(json.loads(out), dict(property=KEY, target="one.hex",
                                               verdict="UNKNOWN", reason="missing input"))

    def test_guide_cannot_follow_a_reassigned_domain_name(self):
        question = display.overview(TERM, "winterlock.app/right-to-exit")
        self.assertNotIn("48 hours", question)
        self.assertIn("ethotype check winterlock.app/right-to-exit", question)

    def test_people_read_an_answer_and_scripts_one_line(self):
        Path("one.hex").write_text("0x00")
        Path("proof.pcc").write_bytes(b"example")
        note = {"summary": "Is it short?", "fail": "It is too long."}
        for status, text in ((0, "PASS  Yes."), (1, "FAIL  It is too long."),
                             (2, "UNKNOWN  The supplied proof is not valid for this contract and rule.")):
            for terminal in (True, False):
                with self.subTest(status=status, terminal=terminal), patch.object(cli, "local_terms", return_value={"rule": TERM}), \
                        patch.object(cli.library, "about", return_value=("example.org", note)), \
                        patch.object(verifier, "verify", return_value=(status,)), \
                        redirect_stderr(StringIO()) as err:
                    rc, out = self.invoke("check", "rule", "one.hex", "--proof", "proof.pcc",
                                          output=Terminal() if terminal else None)
                self.assertEqual(rc, status)
                if terminal:
                    self.assertIn("Is it short?  (example.org)", out)
                    self.assertIn(f"\n{text}\n", out)
                    self.assertIn("one.hex", out)
                    self.assertNotIn("Is it short?", err.getvalue())
                else:
                    self.assertEqual(out.count("\n"), 1)
                    self.assertTrue(out.startswith(text.split()[0] + " source=runtime"), out)
                    self.assertIn("Is it short?", err.getvalue())
                    self.assertEqual("It is too long." in err.getvalue(), status == 1)

    def test_a_proof_in_this_directory_comes_first(self):
        Path("one.hex").write_text("0x00")
        def proof(code):
            return zlib.compress(f"proof-v2 PASS {len(code)} {sha256(code).hexdigest()}\nc True\n".encode())
        fits, other = proof(b"\0"), proof(b"\1")
        for name, block in {"a.rule.pcc": fits, "b.rule.pcc": other, "c.sibling.pcc": fits, "d.rule.pcc": b"junk",
                            "one.pcc": fits, "e.rule.txt": fits}.items():
            Path(name).write_bytes(block)
        Path("link.rule.pcc").symlink_to("a.rule.pcc")
        self.assertEqual([str(path) for path, _ in proving.saved("example.org/rule", b"\0")], ["a.rule.pcc", "one.pcc"])
        with patch.object(cli, "local_terms", return_value={"rule": TERM}), patch.object(cli.toolchain, "require"), \
                patch.object(cli.resolver, "_offers", side_effect=AssertionError("unexpected discovery")), \
                patch.object(verifier, "verify", return_value=(0,)) as verify:
            self.assertEqual(self.invoke("check", "rule", "one.hex")[0], 0)
            verify.assert_called_once_with(KEY, (b"\0",), ((),), (verifier.Claim((0,), TERM, fits),))
        # An invalid one decides nothing. Published proofs are still tried, and a missing one is no FAIL.
        with patch.object(cli, "local_terms", return_value={"rule": TERM}), patch.object(cli.toolchain, "require"), \
                patch.object(cli.resolver, "_offers", return_value=iter(())) as offers, \
                patch.object(verifier, "verify", return_value=(2,)) as verify:
            rc, out = self.invoke("check", "rule", "one.hex")
            self.assertEqual((rc, verify.call_count, offers.call_count), (2, 2, 1))
            self.assertIn("Lean refused", out)
            for path in Path(".").glob("*.pcc"):
                path.unlink()
            offers.return_value = iter(())
            rc, out = self.invoke("check", "rule", "one.hex")
            self.assertEqual(rc, 2)
            self.assertIn("No published proof found for this contract and rule. To prove it yourself, "
                          "run ethotype prove rule one.hex", out)

    def test_only_installed_modules_are_reused(self):
        cache = self.home / "cache"
        cache.mkdir(mode=0o700)

        def compile_modules(folder, env):
            for name in modules.FILES:
                (folder / name).write_bytes(name.encode())

        with patch.object(modules, "private_cache", return_value=cache), \
                patch.object(modules, "compile_into", side_effect=compile_modules) as compiler:
            for name in ["first", "second", "third"]:
                target = self.home / name
                target.mkdir()
                if name == "third":
                    (cache / modules.key() / modules.FILES[0]).write_bytes(b"corrupted")
                modules.stage(target, {})
                self.assertEqual(sorted(p.name for p in target.iterdir()), sorted(modules.FILES))
                for filename in modules.FILES:
                    self.assertEqual((target / filename).read_bytes(), filename.encode())
            self.assertEqual(compiler.call_count, 2)
        with patch.dict(os.environ, ETHOTYPE_NO_CACHE="1"):
            self.assertIsNone(modules.private_cache())

    def test_a_refused_model_cache_says_why(self):
        base = self.home / ".cache"
        self.addCleanup(os.umask, os.umask(0o002))
        self.addCleanup(modules.refuse.cache_clear)
        self.home.chmod(0o755)
        with patch.dict(os.environ, HOME=str(self.home)), redirect_stderr(StringIO()) as err:
            os.environ.pop("XDG_CACHE_HOME", None)
            os.environ.pop("ETHOTYPE_NO_CACHE", None)
            # Whichever command comes first, the folder it creates must be good enough for the models.
            cache.write(cache.directory("blocks"), "x", b"")
            self.assertEqual([p.stat().st_mode & 0o777 for p in (base, base / "ethotype")], [0o700] * 2)
            self.assertEqual(modules.private_cache(), base / "ethotype-lean")
            self.assertEqual(err.getvalue(), "")
            base.chmod(0o775)
            # The checker's own output is captured. The user must still see the reason, once.
            claim = verifier.Claim((0,), TERM, zlib.compress(b"proof-v2 PASS 1 0\n"))
            with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, b"PASS\n")):
                for _ in range(2):
                    self.assertEqual(verifier.verify(KEY, (b"\0",), ((),), (claim,)), (0,))
            self.assertEqual(err.getvalue().count("\n"), 1)
            self.assertIn(f"{base} is open to other users (mode 775)", err.getvalue())
            self.assertEqual(base.stat().st_mode & 0o777, 0o775)
