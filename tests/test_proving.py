"""Offline developer workflow. Real Lean commands are in docs/local-proofs.md."""
from contextlib import chdir, redirect_stderr, redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import shlex
import tempfile
import unittest
from unittest.mock import Mock, patch

from ethotype import cli, composition, content, identity, ipfs, proving, verifier

RULE = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n"
KEY = identity.property_id(RULE)


class Proving(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.home = Path(folder.name).resolve()
        self.enterContext(chdir(self.home))
        self.runtime = Path("example runtime.hex")
        self.runtime.write_text("0x0001\n")
        self.source = self.home / "Proof.lean"
        self.out = self.home / "example runtime.size-limit.pcc"
        self.lean = Mock(return_value=b"proof-v2 PASS checked")
        self.output = StringIO()
        self.enterContext(redirect_stdout(self.output))
        self.enterContext(redirect_stderr(StringIO()))
        self.enterContext(patch.object(ipfs, "_run", side_effect=AssertionError("unexpected IPFS access")))

    def prove(self, rule=RULE, **kwargs):
        proving.prove(identity.property_id(rule), rule, self.runtime, self.lean,
                      ref="size-limit", **kwargs)

    def test_first_proof_then_verdict_in_one_command(self):
        self.prove()
        starter = self.home / "SizeLimit.proof.lean"
        self.assertIn("theorem certificate : Target.property Target.runtime", starter.read_text())
        self.lean.assert_called_once_with("prove", RULE, b"\x00\x01",
                                          trusted_source=starter.resolve(), components=[])
        block = self.out.read_bytes()
        self.assertEqual(composition.unpack(block), self.lean.return_value)
        self.assertIn(content.cid(block), self.output.getvalue())
        self.assertEqual(shlex.split(self.output.getvalue().splitlines()[-1]),
                         ["ethotype", "check", "size-limit", "example runtime.hex"])
        # Again, with a better proof. The author's file stays, and the result replaces the old one.
        starter.write_text("better")
        self.lean.return_value = b"proof-v2 PASS better"
        self.prove()
        self.assertEqual(starter.read_text(), "better")
        self.assertEqual(composition.unpack(self.out.read_bytes()), b"proof-v2 PASS better")

    def test_cli_hints_replay_the_same_local_block_offline(self):
        self.lean.return_value = b"proof-v2 PASS 2 " + sha256(b"\x00\x01").hexdigest().encode() + b"\nc True\n"

        def run(argv):
            with patch("sys.argv", argv):
                self.assertEqual(cli.main(), 0)
            return shlex.split(self.output.getvalue().splitlines()[-1])

        with patch.object(cli, "local_terms", return_value={"size-limit": RULE}), patch.object(cli.toolchain, "require"), \
                patch.object(cli, "lean", self.lean), patch.object(verifier, "verify", return_value=(0,)) as check:
            check_args = run(["ethotype", "prove", "size-limit", str(self.runtime)])
            self.assertEqual(run(check_args)[0], "PASS")
            check.assert_called_once_with(KEY, (b"\x00\x01",), ((),),
                                          (verifier.Claim((0,), RULE, self.out.read_bytes()),))

    def test_an_untouched_starter_also_tries_the_opposite(self):
        tried = []

        def lean(mode, rule, code, trusted_source, components):
            tried.append(trusted_source.read_text())
            if "¬ Target" not in tried[-1].partition("theorem")[2]:
                raise ValueError("is false")
            return b"proof-v2 FAIL"

        self.lean.side_effect = lean
        for _ in range(2):  # The file stays as it was, so the next contract starts from there.
            self.prove()
            self.assertEqual(composition.unpack(self.out.read_bytes()), b"proof-v2 FAIL")
            self.assertEqual((self.home / "SizeLimit.proof.lean").read_text(), tried[0])
        self.assertEqual(len(tried), 4)
        self.lean.side_effect = ValueError("stuck")
        with self.assertRaisesRegex(ValueError, "(?s)stuck.*Edit SizeLimit.proof.lean and run the same command again"):
            self.prove()
        # Never replace what the author wrote by a guess.
        self.lean.reset_mock()
        (self.home / "SizeLimit.proof.lean").write_text("mine")
        with self.assertRaises(ValueError):
            self.prove()
        self.lean.assert_called_once()

    def test_scalar_starter_and_chain_hint(self):
        rule = RULE.replace(b"predicate-v1", b"predicate-v1 storage:0 wallet:owner")
        custom = self.home / "custom.proof"
        self.prove(rule, out=custom)
        self.assertIn("def evaluate (x0 x1 : Nat)", (self.home / "SizeLimit.proof.lean").read_text())
        self.assertTrue(custom.is_file())
        self.assertFalse(self.out.exists())
        self.assertIn("check size-limit ADDRESS", self.output.getvalue())
        self.assertIn("--input owner=VALUE", self.output.getvalue())

    def test_no_overwrites_or_partial_results(self):
        self.source.write_text("existing")
        target = self.home / "absent"
        self.out.symlink_to(target)
        with self.assertRaisesRegex(ValueError, "overwrite"):
            self.prove(source=self.source)
        self.assertFalse(target.exists())
        self.out.unlink()
        self.out.write_text("something else")
        with self.assertRaisesRegex(ValueError, "overwrite"):
            self.prove(source=self.source)
        self.assertEqual(self.out.read_text(), "something else")
        self.lean.assert_not_called()
        self.out.unlink()
        self.lean.side_effect = [ValueError("rejected"), b"", b"x" * (composition.MAX_PROOF + 1)]
        for _ in range(3):
            with self.assertRaises(ValueError):
                self.prove(source=self.source)
            self.assertFalse(self.out.exists())
        self.assertEqual(self.source.read_text(), "existing")
        self.lean.side_effect = None
        self.prove(source=self.source, out=self.home / "named.pcc")
        with self.assertRaisesRegex(ValueError, "overwrite"):
            self.prove(source=self.source, out=self.home / "named.pcc")

    def test_reject_invalid_requests_before_compiling(self):
        with self.assertRaises(ValueError):
            self.prove(source=self.source)
        with self.assertRaisesRegex(ValueError, "output directory"):
            self.prove(source=self.source, out=self.home / "missing" / "proof.pcc")
        with self.assertRaisesRegex(ValueError, "CID"):
            proving.prove(KEY, RULE.replace(b"True", b"False"), self.runtime, self.lean)
        with self.assertRaisesRegex(ValueError, "using"):
            self.prove(RULE.replace(b"predicate-v1", b"predicate-v1 code:0"))
        self.runtime.write_text("0xxyz")
        with self.assertRaisesRegex(ValueError, "runtime hex"):
            self.prove()
        self.assertEqual([p.name for p in self.home.iterdir()], [self.runtime.name])
        self.lean.assert_not_called()

    def test_publication_still_binds_requested_premises(self):
        self.source.touch()
        code = b"\x00\x01"
        self.lean.return_value = composition._header(code, "LINK") + f" - 0:{KEY}\n".encode()
        with patch.object(proving.property_dag, "fetch", return_value=RULE):
            runtime, block = proving.compile_proof(RULE, self.runtime, self.source, self.lean, [(0, KEY)])
            self.assertEqual(runtime, code)
            self.assertEqual(composition.unpack(block), self.lean.return_value)
            self.assertEqual(self.lean.call_args.kwargs["components"], [(0, RULE)])
            self.lean.return_value = self.lean.return_value.replace(b"0:", b"1:")
            with self.assertRaisesRegex(ValueError, "Composition differs"):
                proving.compile_proof(RULE, self.runtime, self.source, self.lean, [(0, KEY)])
