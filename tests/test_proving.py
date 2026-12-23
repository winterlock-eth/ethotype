"""Offline developer workflow. Real Lean commands are in docs/local-proofs.md."""
from contextlib import redirect_stderr, redirect_stdout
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
        self.root = Path(folder.name)
        self.runtime = self.root / "example runtime.hex"
        self.runtime.write_text("0x0001\n")
        self.source = self.root / "Proof.lean"
        self.out = self.runtime.with_suffix(".pcc")
        self.lean = Mock(return_value=b"checked evidence")
        self.output = StringIO()
        self.enterContext(redirect_stdout(self.output))
        self.enterContext(redirect_stderr(StringIO()))
        self.enterContext(patch.object(ipfs, "_run", side_effect=AssertionError("unexpected IPFS access")))

    def prove(self, rule=RULE, **kwargs):
        proving.prove(identity.property_id(rule), rule, self.runtime, self.lean,
                      ref="size-limit", **kwargs)

    def test_scaffold_then_compile(self):
        self.prove(init=self.source)
        self.lean.assert_not_called()
        self.assertIn("theorem certificate : Target.property Target.runtime", self.source.read_text())
        self.assertFalse(self.out.exists())
        self.prove(source=self.source)
        self.lean.assert_called_once_with("prove", RULE, b"\x00\x01",
                                          trusted_source=self.source.resolve(), components=[])
        block = self.out.read_bytes()
        self.assertEqual(composition.unpack(block), self.lean.return_value)
        self.assertIn(content.cid(block), self.output.getvalue())
        self.assertIn("ethotype check size-limit --runtime", self.output.getvalue())

    def test_cli_hints_replay_the_same_local_block_offline(self):
        def run(argv):
            with patch("sys.argv", argv):
                self.assertEqual(cli.main(), 0)
            return shlex.split(self.output.getvalue().splitlines()[-1])

        with patch.object(cli, "local_terms", return_value={"size-limit": RULE}), \
                patch.object(cli, "lean", self.lean), patch.object(verifier, "verify", return_value=(0,)) as check:
            compile_args = run(["ethotype", "prove", "size-limit", str(self.runtime), "--init", str(self.source)])
            check_args = run(compile_args)
            self.assertEqual(run(check_args)[0], "PASS")
            check.assert_called_once_with(KEY, (b"\x00\x01",), ((),),
                                          (verifier.Claim((0,), RULE, self.out.read_bytes()),))

    def test_scalar_starter_and_chain_hint(self):
        rule = RULE.replace(b"predicate-v1", b"predicate-v1 storage:0 wallet:owner")
        self.prove(rule, init=self.source)
        self.assertIn("def evaluate (x0 x1 : Nat)", self.source.read_text())
        custom = self.root / "custom.pcc"
        self.prove(rule, source=self.source, out=custom)
        self.assertTrue(custom.is_file())
        self.assertFalse(self.out.exists())
        self.assertIn("check size-limit ADDRESS", self.output.getvalue())
        self.assertIn("--input owner=VALUE", self.output.getvalue())

    def test_no_overwrites_or_partial_results(self):
        self.source.write_text("existing")
        with self.assertRaisesRegex(ValueError, "overwrite"):
            self.prove(init=self.source)
        self.assertEqual(self.source.read_text(), "existing")
        target = self.root / "absent"
        self.out.symlink_to(target)
        with self.assertRaisesRegex(ValueError, "overwrite"):
            self.prove(source=self.source)
        self.assertFalse(target.exists())
        self.lean.assert_not_called()
        self.out.unlink()
        self.lean.side_effect = [ValueError("rejected"), b"", b"x" * (composition.MAX_PROOF + 1)]
        for _ in range(3):
            with self.assertRaises(ValueError):
                self.prove(source=self.source)
            self.assertFalse(self.out.exists())

    def test_reject_invalid_requests_before_compiling(self):
        with self.assertRaises(ValueError):
            self.prove(init=self.source, out=self.out)
        with self.assertRaises(ValueError):
            self.prove(source=self.source)
        with self.assertRaisesRegex(ValueError, "output directory"):
            self.prove(source=self.source, out=self.root / "missing" / "proof.pcc")
        with self.assertRaisesRegex(ValueError, "CID"):
            proving.prove(KEY, RULE.replace(b"True", b"False"), self.runtime, self.lean, init=self.source)
        with self.assertRaisesRegex(ValueError, "using"):
            self.prove(RULE.replace(b"predicate-v1", b"predicate-v1 code:0"), init=self.source)
        self.runtime.write_text("0xxyz")
        with self.assertRaisesRegex(ValueError, "runtime hex"):
            self.prove(init=self.source)
        self.assertFalse(self.source.exists())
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
