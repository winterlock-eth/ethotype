"""Predicate metadata, wallet arguments and the chain RPC boundary."""
import unittest
from unittest.mock import Mock, call, patch
import zlib

from ethotype import cli, ethereum, inputs, ipfs, verifier

ADDRESS = "0x" + "0a" * 20
BLOCK = {"blockHash": "0x" + "ca" * 32, "requireCanonical": True}
MAX = 2**256 - 1
SOURCES = ("storage:0", "wallet:owner", "address", "chainid")


class Headers(unittest.TestCase):
    def test_roundtrip(self):
        self.assertEqual(inputs.header([]), b"predicate-v1")
        self.assertEqual(inputs.header(SOURCES), b"predicate-v1 storage:0 wallet:owner address chainid")
        for sources in ((), SOURCES, tuple(f"storage:{MAX - i}" for i in range(8))):
            table = inputs.header(sources) + b"\nc Demo.Code\n"
            self.assertEqual(inputs.names(table), sources)
        self.assertNotEqual(inputs.header(SOURCES), inputs.header(list(reversed(SOURCES))))

    def test_malformed_headers(self):
        for line in (b"", b"predicate-v2", b"predicate-v1\r", b"predicate-v1 address ",
                     b"predicate-v1  wallet:owner", b"predicate-v1\taddress", b"predicate-v1 \xff"):
            with self.subTest(line=line), self.assertRaises(ValueError):
                inputs.names(line + b"\n")
        with self.assertRaises(ValueError):
            inputs.names(b"predicate-v1")
        with self.assertRaises(ValueError):
            inputs.header(("wallet:owner\n",))
        for bad in (("x",), ("storage:",), ("storage:00",), ("storage:0x1",), ("storage:-1",),
                    (f"storage:{MAX + 1}",), ("wallet:",), ("wallet:X",), ("wallet:a--b",),
                    ("wallet:" + "x" * 64,), ("wallet:" + ipfs.cid(b"rule"),),
                    ("chainid", "chainid"), ("wallet:x", "wallet:x"),
                    tuple(f"storage:{i}" for i in range(9))):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                inputs.header(bad)
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                inputs.names(("predicate-v1 " + " ".join(bad)).encode() + b"\n")


class Wallet(unittest.TestCase):
    def test_unsigned_inputs(self):
        self.assertEqual(inputs.wallet_values([]), {})
        self.assertEqual(inputs.wallet_values(["a=0", "my-key=0x00aB", f"b={MAX}", f"c={hex(MAX)}"]),
                         {"a": 0, "my-key": 171, "b": MAX, "c": MAX})
        for items in (["x=1", "x=2"], ["address"], ["x="], ["=5"], ["x==3"], ["bad.name=0"],
                      ["X=1"], ["x=-1"], ["x=+1"], ["x= 1"], ["x=1\n"], ["x=0x"],
                      ["x=0x1_0"], ["x=00"], ["x=1.5"], ["x=１"], ["x=0x" + "0" * 65],
                      [f"x={MAX + 1}"], ["x=9" + "0" * 10000]):
            with self.assertRaises(ValueError):
                inputs.wallet_values(items)

    def test_offline(self):
        rpc = Mock()
        self.assertEqual(inputs.collect((), {}, rpc), ())
        self.assertEqual(inputs.collect(("wallet:b", "wallet:a"), {"a": 2, "b": 1},
                                        rpc), (1, 2))
        for wallet in (None, {}, {"owner": True}, {"owner": -1}, {"owner": MAX + 1}):
            with self.assertRaisesRegex(ValueError, "--input owner"):
                inputs.collect(SOURCES, wallet, rpc)
        rpc.assert_not_called()


class Chain(unittest.TestCase):
    def snapshot(self):
        return ethereum.Snapshot(b"code", ADDRESS, "0x2a", BLOCK["blockHash"])

    def test_mixed_order_exact_block_and_no_overrides(self):
        wallet = {"owner": 42, "address": 15, "chainid": 20, "storage:0": 55}
        snapshot = self.snapshot()
        with patch.object(ethereum, "rpc", side_effect=[f"0x{100:064x}", "0x1", hex(MAX)]) as rpc:
            values = inputs.collect((*SOURCES, f"storage:{MAX}"), wallet, snapshot.observe)
            self.assertEqual(values, (100, 42, int(ADDRESS, 16), 1, MAX))
            # A second rule on the same deployment can reuse observations but
            # never takes its wallet expectations from the previous check.
            self.assertEqual(inputs.collect(SOURCES, {"owner": 7}, snapshot.observe),
                             (100, 7, int(ADDRESS, 16), 1))
            self.assertEqual(rpc.call_args_list, [
                call("eth_getStorageAt", [ADDRESS, "0x0", BLOCK]),
                call("eth_chainId", []),
                call("eth_getStorageAt", [ADDRESS, hex(MAX), BLOCK]),
            ])

    def test_cache_is_local_to_one_check_and_never_stores_bad_data(self):
        with patch.object(ethereum, "rpc", side_effect=["0x1", f"0x{1:064x}", f"0x{2:064x}"]) as rpc:
            snapshot = self.snapshot()
            with self.assertRaises(ValueError):
                snapshot.observe("storage:0")
            self.assertEqual(snapshot.observe("storage:0"), 1)
            self.assertEqual(snapshot.observe("storage:0"), 1)
            other = ethereum.Snapshot(b"code", ADDRESS, "0x2b", "0x" + "ab"*32)
            self.assertEqual(other.observe("storage:0"), 2)
            self.assertEqual(rpc.call_count, 3)

    def test_chain_fields_require_deployed_target(self):
        with patch.object(ethereum, "rpc") as rpc:
            for source in ("storage:0", "address", "chainid"):
                with self.assertRaises(ValueError):
                    inputs.collect((source,), {source: 0}, ethereum.Snapshot(b"code").observe)
            rpc.assert_not_called()

    def test_snapshot_rejects_partial_or_unpinned_observations(self):
        for address, block, key in ((None, "0x1", BLOCK["blockHash"]), ("0x1234", "0x1", BLOCK["blockHash"]),
                                    (ADDRESS, None, None), (ADDRESS, "latest", BLOCK["blockHash"]),
                                    (ADDRESS, "0x01", BLOCK["blockHash"]), (ADDRESS, "0x1", {}),
                                    (ADDRESS, "0x1", "0x1234"), (ADDRESS, "0x1", None)):
            with self.assertRaises(ValueError):
                ethereum.Snapshot(b"code", address, block, key)

    def test_undeployed_address_has_no_runtime(self):
        head = {"number": "0x1", "hash": BLOCK["blockHash"]}
        with patch.object(ethereum, "rpc", side_effect=[head, "0x"]), self.assertRaisesRegex(
                ValueError, "No deployed code"):
            ethereum.subject(ADDRESS)

    def test_strict_rpc_results(self):
        cases = {
            "chainid": ("0x00", "0x", hex(MAX + 1), "1", 1, None),
            "storage:1": ("0x0", "0x", "0x" + "F" * 65, "0x" + "x" * 64, 0, None),
        }
        for source, results in cases.items():
            for value in results:
                with self.subTest(source=source, value=value), self.assertRaises(ValueError):
                    with patch.object(ethereum, "rpc", return_value=value):
                        inputs.collect((source,), {}, self.snapshot().observe)


class SnapshotChecks(unittest.TestCase):
    def test_code_storage_and_wallet_inputs_for_a_mixed_catalog(self):
        chain = Mock(side_effect=[
            {"number": "0x1", "hash": BLOCK["blockHash"]}, "0x01", "0x" + "0"*63 + "7",
        ])
        rules = [b"predicate-v1\n", b"predicate-v1 storage:0 wallet:owner\n"]
        with patch.object(ethereum, "rpc", chain), patch.object(cli.library, "about", return_value=(None, {})), \
                patch.object(cli, "listing", return_value=Mock(entries={"a": "x", "b": "y"})), \
                patch.object(cli.property_dag, "fetch", side_effect=rules), \
                patch.object(ipfs, "discover", return_value=["cid"]), patch("builtins.print"), \
                patch.object(ipfs, "get", return_value=zlib.compress(b"proof")), \
                patch.object(verifier, "verify", side_effect=[(0,), (1,)]) as verify:
            self.assertEqual(cli.check_all(None, ADDRESS, {"owner": 42}), 1)
        self.assertEqual(chain.call_args_list, [
            call("eth_getBlockByNumber", ["latest", False]),
            call("eth_getCode", [ADDRESS, BLOCK]),
            call("eth_getStorageAt", [ADDRESS, "0x0", BLOCK])])
        self.assertEqual(verify.call_args_list, [
            call("x", (b"\1",), ((),), (verifier.Claim((0,), rules[0], zlib.compress(b"proof")),)),
            call("y", (b"\1",), ((7, 42),), (verifier.Claim((0,), rules[1], zlib.compress(b"proof")),))])

    def test_wrong_or_missing_wallet_inputs_prevent_discovery(self):
        snapshot = ethereum.Snapshot(b"\x00")
        with patch.object(cli.property_dag, "fetch", return_value=b"predicate-v1 wallet:a\n"), \
                patch.object(ipfs, "discover") as discover:
            for wallet in ({}, {"x": 4}, {"a": 4, "x": 4}):
                with self.assertRaises(ValueError):
                    cli.verdict("cid", snapshot, wallet)
            discover.assert_not_called()
