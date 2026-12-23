"""Small evaluator and trusted preparation boundary. Real Lean runs in tools/examples recovery."""
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import zlib

from ethotype import content, identity, predicate, verifier

NAMES = ("storage:0", "storage:1", "wallet:signer")
RULE = b"predicate-v1 storage:0 storage:1 wallet:signer\n"
PROP = identity.property_id(RULE)
CODE = b"\x00\x01"
CLAIM = verifier.Claim((0,), RULE, zlib.compress(b"proof"))
PROGRAM = "2z!02=1z=12=|&&"
PACKET = predicate._package(PROP, CODE, NAMES, CLAIM.proof, PROGRAM)
PIN = content.cid(PACKET)
OBS = dict(zip(NAMES, (42, 0, 42)))


class Prepared(unittest.TestCase):
    def test_decisions_cover_bounds_and_aliases(self):
        for x, y, key in product((0, 1, 42, 2**256 - 1), repeat=3):
            values = dict(zip(NAMES[::-1], (key, y, x)))
            verdict = predicate.evaluate(PACKET, PIN, CODE, values, property_id=PROP)
            expected = key != 0 and x == key and y in (0, key)
            self.assertEqual(verdict["verdict"], "PASS" if expected else "FAIL")
            self.assertEqual(verdict["proof"], content.cid(CLAIM.proof))

    def test_unknown_for_wrong_bindings(self):
        for field in (b"storage:0", b"wallet:signer", b"runtime_sha256", PROP.encode(),
                      content.cid(CLAIM.proof).encode(), PROGRAM.encode(), b"pcc-guard-v1"):
            packet = PACKET.replace(field, b"x")
            self.assertNotEqual(packet, PACKET)
            self.assertEqual(predicate.evaluate(packet, PIN, CODE, OBS)["verdict"], "UNKNOWN")
        for pin, code, name in [(PIN, CODE[1:], PROP), (PIN, CODE, "wrong"), ("", CODE, PROP)]:
            result = predicate.evaluate(PACKET, pin, code, OBS, property_id=name)
            self.assertEqual(result["verdict"], "UNKNOWN")

    def test_bad_programs_fail_closed_even_with_matching_digest(self):
        for program in ("", "2", "7z=", "z=", "01&", "02=!", "02=22==", "02=z", "02=X", "z"*128):
            packet = PACKET.replace(PROGRAM.encode(), program.encode())
            result = predicate.evaluate(packet, content.cid(packet), CODE, OBS)
            self.assertEqual(result["verdict"], "UNKNOWN")

    def test_no_default_inputs_or_coercion(self):
        for obs in ({}, dict(OBS, extra=0), dict(list(OBS.items())[1:]),
                    *({**OBS, "storage:1": x} for x in (False, None, "0", -1, 2**256))):
            self.assertEqual(predicate.evaluate(PACKET, PIN, CODE, obs)["verdict"], "UNKNOWN")

    def test_only_complete_kernel_success_can_produce_a_packet(self):
        with patch.object(subprocess, "run") as run:
            with self.assertRaises(ValueError):
                verifier.prepare("wrong property", CODE, CLAIM)
            run.assert_not_called()
            for rc, out in [(1, b"PROGRAM 02=\n"), (0, b"PASS\n"), (0, b"PROGRAM 02="),
                            (0, b"PROGRAM 02=\nPROGRAM 01=\n"), (0, b"PROGRAM 00&\n")]:
                run.return_value = subprocess.CompletedProcess([], rc, out)
                with self.assertRaises(ValueError):
                    verifier.prepare(PROP, CODE, CLAIM)
            run.return_value = subprocess.CompletedProcess([], 0, f"PROGRAM {PROGRAM}\n".encode())
            self.assertEqual(verifier.prepare(PROP, CODE, CLAIM), PACKET)
            self.assertEqual(run.call_args.args[0][1], "prepare")

    def test_runtime_only_install(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            modules = root / "ethotype"
            modules.mkdir()
            for module in ("predicate.py", "inputs.py", "content.py"):
                (modules / module).write_bytes((identity.ROOT / module).read_bytes())
            code = f"""
import sys, os
sys.path.insert(0, os.getcwd())
from ethotype import predicate
assert predicate.evaluate({PACKET!r}, {PIN!r}, {CODE!r}, {OBS!r})['verdict'] == 'PASS'
assert 'subprocess' not in sys.modules and 'socket' not in sys.modules
"""
            subprocess.run([sys.executable, "-ISB", "-c", code], cwd=root, check=True)

    def test_cli_offline_runtime(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / "runtime.hex").write_text(CODE.hex())
            packet = directory / "guard.json"
            packet.write_bytes(PACKET)
            args = [identity.ROOT / "__main__.py", "evaluate", "guard.json", "runtime.hex", "--expect", PIN,
                    "--input", "wallet:signer=0x2a", "--input", "storage:0=42"]
            for extra, status in [(["--input", "storage:1=0"], 0), (["--input", "storage:1=99"], 1),
                                  ([], 2), (["--input", "storage:0=0"], 64)]:
                run = subprocess.run([*args, *extra], cwd=directory, capture_output=True)
                self.assertEqual(run.returncode, status, run)
                if status < 3:
                    self.assertEqual(run.stdout.split()[0], (b"PASS", b"FAIL", b"UNKNOWN")[status])
            packet.write_bytes(PACKET.replace(PROGRAM.encode(), b"02="))
            run = subprocess.run([*args, "--input", "storage:1=99"], cwd=directory, capture_output=True)
            self.assertEqual(run.returncode, 2)
            self.assertIn(b"UNKNOWN", run.stdout)
