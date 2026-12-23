"""Small regression checks for the experimental replay boundary. No Lean build needed."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch
import zlib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE), str(ROOT / "tests/integration"), str(ROOT)]
from examples.recovery.guard import evaluate as ask
from formats import DAG, RAW, cid, guard
from exchange import LIMIT, NAMES, WIRE_LIMIT, descriptor, fetch, inflate, local, publish, replay
from policy import PROPERTY, evaluate


class ReplayBoundary(unittest.TestCase):
    def test_exactly_one_proof(self):
        proof = zlib.compress(b"payment")
        self.assertEqual(inflate(proof), b"payment")
        for raw in (b"", proof[:-1], proof + proof, proof + b"\x00", zlib.compress(b"")):
            with self.subTest(size=len(raw)), self.assertRaises(ValueError):
                inflate(raw)

    def test_expansion_limit(self):
        self.assertEqual(len(inflate(zlib.compress(bytes(LIMIT)))), LIMIT)
        with self.assertRaises(ValueError):
            inflate(zlib.compress(bytes(LIMIT + 1)))

    def test_reject_before_lean(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            source = work / "incoming"
            source.mkdir()
            lean = Mock()
            for names, proof, error in [
                (NAMES, bytes(WIRE_LIMIT + 1), "oversized"),
                (NAMES[::-1], zlib.compress(b"proof"), "input order"),
                (NAMES, zlib.compress(b"proof"), "wallet policy"),
            ]:
                (source / "property.expr").write_bytes(" ".join(("predicate-v1", *names)).encode() + b"\n")
                (source / "proof.zlib").write_bytes(proof)
                with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                    replay(work, lean, b"local model", *local(source), b"\x00")
                lean.assert_not_called()
                self.assertFalse((work / "runtime.bin").exists())

    def test_wallet_requires_lifecycle_even_with_matching_guard_and_pin(self):
        old = "bafyreih4neflvrneuxbvgd7jg6ke2lrn6knw2c57i4mvnbvzv3ntmgozcu"
        code = b"example"
        obs = {"storage:0": 7, "wallet:signer": 7}
        for prop, expected in ((old, "UNKNOWN"), (PROPERTY, "PASS")):
            packet = guard(prop, code, b"test proof", NAMES, "1z!01=&")
            pin = cid(packet)
            self.assertEqual(ask(packet, pin, code, obs, prop=prop)["verdict"], "PASS")
            self.assertEqual(evaluate(packet, pin, code, obs)["verdict"], expected)
            self.assertEqual(evaluate(packet + b" ", pin, code, obs)["verdict"], "UNKNOWN")
            self.assertEqual(evaluate(packet, pin, code + b"!", obs)["verdict"], "UNKNOWN")

    def test_publication_allowlist_and_fetch(self):
        manifest, rule, proof = b"model", b"rule", b"proof"
        root = descriptor(manifest, cid(rule))
        files = {"model.json": manifest, "property.expr": rule, "proof.zlib": proof,
                 "property.cbor": root, "prepared.json": b"private", "runtime.hex": b"00"}
        blocks = {}

        def store(env, data, codec="raw"):
            key = cid(data, {"raw": RAW, "dag-cbor": DAG}[codec])
            blocks[key] = data
            return key

        with patch("exchange.put", store), patch("builtins.print"):
            publish(files)
        self.assertEqual(set(blocks.values()), {manifest, rule, proof, root})
        with patch("exchange.PROPERTY", cid(root, DAG)), patch(
                "exchange.get", lambda key, limit: blocks[key]):
            self.assertEqual(fetch(manifest, cid(proof)), (rule, proof))
            with self.assertRaisesRegex(ValueError, "model"):
                fetch(b"wrong model", cid(proof))
            blocks[cid(manifest)] = b"damaged"
            with self.assertRaisesRegex(ValueError, "manifest"):
                fetch(manifest, cid(proof))


if __name__ == "__main__":
    unittest.main()
