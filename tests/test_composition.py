"""Observation binding and discovery boundaries, independent of the live Lean demo."""
from hashlib import sha256
import unittest
from unittest.mock import call, patch
import zlib

from ethotype import cli, composition as link, ethereum, inputs, ipfs, property_dag, resolver, verifier

PROXY = b"\x00\x01"
IMPL = b"\x00\x02"
BLOCK = "0x" + "ef" * 32
SELECTOR = {"blockHash": BLOCK, "requireCanonical": True}
FIRST = "0x" + "01" * 20
SECOND = "0x" + "02" * 20
CHILD = "0x" + "03" * 20
RULE = b"predicate-v1 code:1 storage:0 wallet:owner\n"
ROOT = ipfs.cid(b"root", ipfs.DAG)
LEAF = ipfs.cid(b"child", ipfs.DAG)
TARGET = ipfs.cid(b"policy", ipfs.DAG)
LINK = link._header(PROXY, "LINK") + f" 0 0:{ROOT} 1:{LEAF}\n".encode()
WALLET = {"owner": 42}


def word(number):
    return f"0x{number:064x}"


class Observations(unittest.TestCase):
    def test_code_source_is_unambiguous_and_committed(self):
        names = inputs.names(RULE)
        self.assertEqual(inputs.header(names) + b"\n", RULE)
        self.assertNotEqual(property_dag.predicate(RULE), property_dag.predicate(RULE.replace(b":1", b":2")))
        for invalid in [("code:00",), ("code:-1",), ("code:0x1",), ("code:",),
                        ("code:1", "code:2/1"), ("code:1/2",), ("code:1", "code:1/02"), ("address", "code:1"), (f"code:{2**256}",)]:
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                inputs.header(invalid)

    def test_one_snapshot_separate_owners_and_shared_code(self):
        replies = [{"hash": BLOCK, "number": "0x7"}, "0x0001", "0x0001",
                   word(42), word(int(CHILD, 16)), "0x0002", word(77), word(int(CHILD, 16))]

        claims = (verifier.Claim((0, 1), RULE, b"sample"),)

        with patch.object(ethereum, "rpc", side_effect=replies) as rpc, \
                patch.object(property_dag, "fetch", return_value=RULE), \
                patch.object(resolver, "resolve", return_value=[claims]), \
                patch.object(verifier, "verify", return_value=(0, 1)) as replay, patch("builtins.print") as output:
            self.assertEqual(cli.check_batch(TARGET, [FIRST, SECOND], None, WALLET), 1)
        replay.assert_called_once_with(TARGET, (PROXY, IMPL), ((42, 42), (77, 42)), claims)
        self.assertEqual([args.args[1].split()[0] for args in output.call_args_list], ["PASS", "FAIL"])
        self.assertEqual(rpc.call_args_list, [
            call("eth_getBlockByNumber", ["latest", False]),
            call("eth_getCode", [FIRST, SELECTOR]),
            call("eth_getCode", [SECOND, SELECTOR]),
            call("eth_getStorageAt", [FIRST, "0x0", SELECTOR]),
            call("eth_getStorageAt", [FIRST, "0x1", SELECTOR]),
            call("eth_getCode", [CHILD, SELECTOR]),
            call("eth_getStorageAt", [SECOND, "0x0", SELECTOR]),
            call("eth_getStorageAt", [SECOND, "0x1", SELECTOR]),
        ])

    def test_no_packed_null_self_or_unavailable_target(self):
        for bad in (0, 2**160, int(FIRST, 16)):
            snap = ethereum.Snapshot(PROXY, FIRST, "0x7", BLOCK)
            with patch.object(ethereum, "rpc", return_value=word(bad)) as rpc, self.assertRaises(ValueError):
                snap.dependency("code:1")
            rpc.assert_called_once()
        with patch.object(ethereum, "rpc", return_value="0x"), self.assertRaises(ValueError):
            snap.at(CHILD)
        with self.assertRaises(ValueError):
            resolver.observe([ethereum.Snapshot(PROXY)], inputs.names(RULE), WALLET)

    def test_missing_expected_owner_and_extra_sources(self):
        snap = ethereum.Snapshot(PROXY, FIRST, "0x7", BLOCK)
        with patch.object(ethereum, "rpc") as rpc, patch.object(property_dag, "fetch", return_value=RULE):
            for wallet in ({}, dict(WALLET, implementation=int(CHILD, 16))):
                with self.assertRaises(ValueError):
                    cli.verdict(TARGET, snap, wallet)
            with self.assertRaises(ValueError):
                cli.check_batch(TARGET, [FIRST] * 101, None, WALLET)
            rpc.assert_not_called()

    def test_nested_paths_use_parent_storage_and_one_block(self):
        target = ethereum.Snapshot(PROXY, FIRST, "0x7", BLOCK)
        replies = [word(int(SECOND, 16)), "0x0002", word(int(CHILD, 16)), "0x01", word(int(CHILD, 16))]
        names = ("code:1", "code:1/2", "code:2")
        with patch.object(ethereum, "rpc", side_effect=replies) as rpc:
            codes, addresses, rows = resolver.observe([target], names, {})
        self.assertEqual(codes, (PROXY, IMPL, b"\x01", b"\x01"))
        self.assertEqual(addresses, ((SECOND, CHILD, CHILD),))
        self.assertEqual(rows, ((),))
        self.assertEqual(rpc.call_args_list, [
            call("eth_getStorageAt", [FIRST, "0x1", SELECTOR]),
            call("eth_getCode", [SECOND, SELECTOR]),
            call("eth_getStorageAt", [SECOND, "0x2", SELECTOR]),
            call("eth_getCode", [CHILD, SELECTOR]),
            call("eth_getStorageAt", [FIRST, "0x2", SELECTOR]),
        ])


STATIC = b"predicate-v1\n"


def evidence(*refs, code=PROXY):
    if not refs:
        return link._header(code, "PASS") + b"\n"
    return link._header(code, "LINK") + (" - " + " ".join(refs) + "\n").encode()


class Discovery(unittest.TestCase):
    def setUp(self):
        self.rules = {ROOT: STATIC, LEAF: STATIC, TARGET: STATIC}
        self.proofs = {}
        self.data = {}
        self.enterContext(patch.object(property_dag, "fetch", side_effect=self.rules.__getitem__))
        self.enterContext(patch.object(ipfs, "get", side_effect=self.data.__getitem__))
        self.lookup = self.enterContext(patch.object(ipfs, "discover",
            side_effect=lambda prop, digest, *_: self.proofs.get((prop, digest), ())))

    def offer(self, prop, raw, code=PROXY):
        cid = ipfs.cid(zlib.compress(raw))
        self.proofs.setdefault((prop, sha256(code).hexdigest()), []).append(cid)
        self.data[cid] = zlib.compress(raw)
        return cid

    def resolve(self, *codes):
        return next(resolver.resolve(TARGET, self.rules[TARGET], codes or (PROXY,)), None)

    def test_diamond_and_same_subject_cli(self):
        right = ipfs.cid(b"right", ipfs.DAG)
        self.rules[right] = STATIC
        top = self.offer(TARGET, evidence(f"0:{ROOT}", f"0:{right}"))
        left = self.offer(ROOT, evidence(f"0:{LEAF}"))
        other = self.offer(right, evidence(f"0:{LEAF}") + b"alternative")
        leaf = self.offer(LEAF, evidence())
        with patch.object(verifier, "verify", return_value=(0,)):
            status, detail = cli.verdict(TARGET, ethereum.Snapshot(PROXY), {})
        self.assertEqual(status, 0)
        self.assertIn(f"proof={top}", detail)
        self.assertIn(f"components={leaf},{left},{other}", detail)
        self.assertEqual(self.lookup.call_count, 4)

    def test_positions_survive_equal_bytes_and_reuse_search(self):
        self.rules[TARGET] = b"predicate-v1 code:1 code:2\n"
        self.offer(TARGET, evidence(f"1:{LEAF}", f"2:{LEAF}"))
        self.offer(LEAF, evidence(code=IMPL), IMPL)
        claims = self.resolve(PROXY, IMPL, IMPL)
        self.assertEqual(self.lookup.call_count, 2)
        self.assertEqual([c.positions for c in claims], [(1,), (2,), (0, 1, 2)])

    def test_relative_path_cannot_be_rewired(self):
        self.rules[TARGET] = b"predicate-v1 code:1 code:2 code:1/2\n"
        self.rules[ROOT] = b"predicate-v1 code:2\n"
        self.offer(TARGET, evidence(f"1,2:{ROOT}"))
        self.offer(ROOT, evidence(f"1:{LEAF}"))
        self.offer(LEAF, evidence())
        codes = (PROXY,) * 4
        self.assertIsNone(self.resolve(*codes))
        self.offer(TARGET, evidence(f"1,3:{ROOT}"))
        self.assertEqual([c.positions for c in self.resolve(*codes)], [(3,), (1, 3), (0, 1, 2, 3)])

    def test_provider_cannot_request_more_storage(self):
        self.rules[TARGET] = RULE
        self.rules[ROOT] = b"predicate-v1 code:7\n"
        self.offer(TARGET, evidence(f"1,0:{ROOT}"))
        snap = ethereum.Snapshot(PROXY, FIRST, "0x7", BLOCK)
        replies = [word(42), word(int(CHILD, 16)), "0x0002"]
        with patch.object(ethereum, "rpc", side_effect=replies) as rpc:
            self.assertEqual(cli.verdict(TARGET, snap, WALLET)[0], 2)
        self.assertEqual(rpc.call_count, 3)

    def test_recover_from_cycle_wrong_bytes_and_bad_replay(self):
        self.offer(TARGET, evidence(f"0:{ROOT}"))
        self.offer(ROOT, evidence(f"0:{TARGET}"))
        self.offer(ROOT, evidence(code=IMPL))
        self.offer(ROOT, evidence() + b"invalid")
        good = self.offer(ROOT, evidence())
        with patch.object(verifier, "verify", side_effect=[(2,), (0,)]):
            status, detail = cli.verdict(TARGET, ethereum.Snapshot(PROXY), {})
        self.assertEqual(status, 0)
        self.assertIn(f"components={good}", detail)

    def test_too_deep(self):
        key = TARGET
        for i in range(link.MAX_NODES):
            child = ipfs.cid(str(i).encode(), ipfs.DAG)
            self.rules[child] = STATIC
            self.offer(key, evidence(f"0:{child}"))
            key = child
        self.offer(key, evidence())
        self.assertIsNone(self.resolve())
        self.assertEqual(self.lookup.call_count, link.MAX_NODES)

    def test_bounded_replay_of_bad_candidates(self):
        self.offer(TARGET, evidence(f"0:{ROOT}"))
        for i in range(10):
            self.offer(ROOT, evidence() + bytes([i]))
        with patch.object(verifier, "verify", return_value=(2,)) as verify:
            self.assertEqual(cli.verdict(TARGET, ethereum.Snapshot(PROXY), {})[0], 2)
            self.assertEqual(verify.call_count, resolver.MAX_REPLAYS)

    def test_header_and_component_bounds(self):
        self.assertEqual(link.premises(LINK, PROXY), [((0,), ROOT), ((1,), LEAF)])
        for bad in (LINK[:-1], LINK.replace(b" 0:", b" 00:"), LINK.replace(b" 0:", b" 0,0:"),
                    evidence(*([f"0:{ROOT}"] * 9)), LINK.replace(b"LINK", b"EVAL"), LINK.replace(ROOT.encode(), b"fake"),
                    LINK.replace(LEAF.encode(), ipfs.cid(b"raw").encode()), LINK.replace(b" 0 ", b" 0 0 "),
                    LINK.replace(sha256(PROXY).hexdigest().encode(), b"0"*64)):
            with self.assertRaises(ValueError):
                link.premises(bad, PROXY)
        for data in (RULE, b"predicate-v1 wallet:owner\n", b"predicate-v1\nc Exit.Policy\n"):
            with self.assertRaises(ValueError):
                link.bind(("1",), 0, data)
        with self.assertRaises(ValueError):
            link.bind(("1",), 2, STATIC)
