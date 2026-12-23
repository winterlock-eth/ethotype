"""Run from the root with tools/test transport."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import os
import secrets
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import zlib

from ethotype import cli, composition, ethereum, identity, ipfs, models, property_dag as dag, verifier
from integration.install_wallet import install
from integration.local import node, run, swarm


TERM = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n"
OTHER = TERM.replace(b"True", b"False")
EXIT_RULE = b"predicate-v1\nc Exit.NoOutsiderWrites\n"


def publish_term(term):
    ipfs.put(term)
    return ipfs.put(dag.predicate(term), ipfs.DAG)


@patch.dict(os.environ, IPFS_PATH="/unused-kubo-test-repo")
class Transport(unittest.TestCase):
    def test_strict_raw_cid(self):
        key = ipfs.cid(b"helloworld")
        self.assertEqual(key, "bafkreietnimfzkvcm25zzpuyd2pals3yzvzswczsqdvzirasxnxy7dyhv4")
        for bad in (key.upper(), key + "/x", key[:-1] + "5", key.replace("bafk", "bafy")):
            self.assertFalse(ipfs.valid(bad))
        with patch.object(ipfs, "_run", return_value=b"other"), self.assertRaises(ValueError):
            ipfs.get(key)
        with patch.object(ipfs, "_run", return_value=b"helloworld"), self.assertRaises(ValueError):
            ipfs.get(key, 9)

    def test_property_identity(self):
        raw = dag.predicate(TERM)
        self.assertEqual(len(raw), 99)
        self.assertNotEqual(raw, dag.predicate(OTHER))
        with self.assertRaises(ValueError):
            dag.fetch(ipfs.cid(raw))
        # Original 48-hour root, kept as a rejection fixture only.
        legacy = bytes.fromhex(
            "a365636c61696d6b457869742e506f6c696379677365636f6e64731a0002a300"
            "6b646566696e6974696f6e73d82a58250001711220eaaf9062fcc812580f0e95"
            "06cffc0abb15882663f6febd77b7e83f59714a6489")
        with patch.object(ipfs, "get", return_value=legacy) as get, self.assertRaises(ValueError):
            dag.fetch(ipfs.cid(legacy, ipfs.DAG))
        get.assert_called_once()
        with patch.object(identity, "SOURCES", {"lean/lean-toolchain": "wrong"}), \
                patch.object(ipfs, "get", return_value=raw), self.assertRaises(ValueError):
            dag.fetch(ipfs.cid(raw, ipfs.DAG))

    def test_model_bound_to_expression(self):
        for term, selected, wrong in ((TERM, models.BYTECODE, models.EXIT),
                                      (EXIT_RULE, models.EXIT, models.BYTECODE)):
            self.assertEqual(models.select(term), selected)
            forged = dag.root(dag.model_cid(wrong), ipfs.cid(term))
            with patch.object(ipfs, "get", side_effect=[forged, term]), self.assertRaises(ValueError):
                dag.fetch(ipfs.cid(forged, ipfs.DAG))
        self.assertEqual(dag.model_cid(models.EXIT),
                         "bafyreihkv6igf7gicjma6duva3h7ycv3cwecmy7w726xpn7ih5mxcstere")

    def test_catalog_pins_only_referenced_models(self):
        for rules, models_used in (((TERM, OTHER), (models.BYTECODE,)),
                                   ((TERM, OTHER, EXIT_RULE), models.INSTALLED)):
            cids = {ipfs.cid(dag.predicate(term), ipfs.DAG): term for term in rules}
            with patch.object(ipfs, "put", side_effect=ipfs.cid) as put, patch.object(cli, "lean"):
                cli.publish_rules(cids)
            expected = 2 * len(cids) + sum(1 + len(m.parts) for m in models_used)
            self.assertEqual(put.call_count, expected)
            for model in models_used:
                put.assert_any_call(dag.index(model), ipfs.DAG)

    def test_corrupt_definitions(self):
        raw = dag.predicate(TERM)
        key = ipfs.cid(raw, ipfs.DAG)
        for blocks in ([raw, TERM, b"wrong"], [raw, TERM, dag.index(models.BYTECODE), zlib.compress(b"z")],
                       [raw, TERM, dag.index(models.BYTECODE), zlib.compress(b"x"*1300000)]):
            with patch.object(ipfs, "get", side_effect=blocks), self.assertRaises(ValueError):
                dag.definitions(key)
        with patch.object(ipfs, "_run", return_value=raw + b"x"), self.assertRaises(ValueError):
            ipfs.get(key)

    def test_dag_roundtrip(self):
        with swarm(indexes=False) as (publisher, client):
            with patch.dict(os.environ, publisher, clear=True):
                dag.publish_definitions(models.INSTALLED)
                first, second = publish_term(TERM), publish_term(OTHER)
                third = publish_term(EXIT_RULE)
                for root, term in ((first, TERM), (second, OTHER)):
                    root_obj = json.loads(ipfs._run("dag", "get", root))
                    self.assertEqual(root_obj, {"model": {"/": dag.model_cid(models.BYTECODE)},
                                                "predicate": {"/": ipfs.cid(term)}})
                    self.assertEqual(set(ipfs._text("refs", "-r", root).splitlines()),
                                     {ipfs.cid(term), dag.model_cid(models.BYTECODE), *(k for _, k, _ in models.BYTECODE.parts)})
                archive = ipfs._run("dag", "export", first)
                self.assertIn(TERM, archive)
                self.assertIn(dag.index(models.BYTECODE), archive)
                self.assertNotIn(OTHER, archive)
                self.assertNotIn(dag.index(models.EXIT), archive)
            with patch.dict(os.environ, client, clear=True):
                # The receiver has no bundled chunks and starts with an empty store.
                wallet = install(Path(client["HOME"]) / "verifier")
                self.assertFalse((wallet / "ethotype/lean/exit").exists())
                self.assertFalse((wallet / "ethotype/lean/bytecode").exists())
                def fetch(key):
                    return subprocess.check_output(
                        [wallet / "ethotype/__main__.py", "fetch", "--definitions", key],
                        cwd=client["HOME"], env=client, timeout=60)
                self.assertEqual(dag.fetch(first), TERM)
                self.assertEqual(len(ipfs.get(first)), 99)
                export = fetch(first)
                self.assertEqual(sha256(export).hexdigest(),
                                 "4ae97b0887e1cc18af7a5f758980edc30b1e1f89ce060814e51b14b8a306ab06")
                self.assertEqual(dag.fetch(second), OTHER)
                self.assertEqual(fetch(second), export)
                self.assertEqual(dag.fetch(third), EXIT_RULE)
                self.assertEqual(sha256(fetch(third)).hexdigest(),
                                 "03c35fba35f614bad68add6545f51c737c97a1f8e1ee8b9a41750792d6867ca6")

    @patch.dict(os.environ, ETH_RPC_URL="http://localhost")
    def test_bad_rpc(self):
        for body in (b"{", b'{"jsonrpc":"2.0","id":true,"result":"0x1"}',
                     b'{"jsonrpc":"2.0","id":1,"error":{},"result":"0x1"}',
                     b'{"jsonrpc":"2.0","id":1,"result":"0x00"}', b"x"*4097):
            with patch.object(ethereum, "urlopen", return_value=BytesIO(body)), self.assertRaises(ValueError):
                cli.subject("0x" + "00"*20)

    @patch.dict(os.environ, ETH_RPC_URL="")
    def test_public_services_take_over_and_are_named(self):
        self.addCleanup(ethereum.public.cache_clear)
        def answer(result):
            return BytesIO(json.dumps({"jsonrpc": "2.0", "id": 1, "result": result}).encode())
        ethereum.public.cache_clear()
        self.assertIsNone(ethereum.service())
        # The first is down, the second is on another chain, the third serves the whole command.
        with patch.object(ethereum, "urlopen", side_effect=[OSError("down"), answer("0x5"), answer("0x1"),
                                                            answer("0x1"), answer("0x1")]) as opened:
            for _ in range(2):
                self.assertEqual(ethereum.rpc("eth_chainId", []), "0x1")
        used = [call.args[0].full_url for call in opened.call_args_list]
        self.assertEqual(used, [*ethereum.PUBLIC[:3], ethereum.PUBLIC[2], ethereum.PUBLIC[2]])
        self.assertEqual(ethereum.service(), ethereum.PUBLIC[2].split("/")[2])
        with patch.dict(os.environ, ETH_RPC_URL="https://node.example/secret-key"):
            self.assertIsNone(ethereum.service())  # A private address never reaches the output.
        ethereum.public.cache_clear()
        with patch.object(ethereum, "urlopen", side_effect=OSError("down")), \
                self.assertRaisesRegex(ValueError, "No public Ethereum service answered"):
            ethereum.rpc("eth_chainId", [])

    def test_checker_errors_are_unknown(self):
        for rc, text in [(1, b""), (0, b"FAIL\n"), (1, b"PASS\n"), (0, b"PASS\nerror")]:
            result = subprocess.CompletedProcess([], rc, text)
            with patch.object(subprocess, "run", return_value=result):
                claim = verifier.Claim((0,), TERM, zlib.compress(b"bad"))
                self.assertEqual(verifier.verify(identity.property_id(TERM), (b"x",), ((),), (claim,)), (2,))

    def test_strict_proof_stream(self):
        full = zlib.compress(b"x" * composition.MAX_PROOF)
        self.assertEqual(len(composition.unpack(full)), composition.MAX_PROOF)
        bad = [b"", b"bad", full[:-1], full + b"x", full + full, zlib.compress(b""),
               zlib.compress(b"x" * (composition.MAX_PROOF + 1))]
        for encoded in bad:
            with self.assertRaises((ValueError, zlib.error)):
                composition.unpack(encoded)

    @patch("ethotype.cli.property_dag.fetch", return_value=TERM)
    @patch("ethotype.cli.subject", return_value=ethereum.Snapshot(b"x"))
    @patch("ethotype.cli.ipfs.discover", return_value=["truncated", "invalid", "valid"])
    @patch("ethotype.cli.ipfs.get", side_effect=[b"x", zlib.compress(b"bad"), zlib.compress(b"ok")])
    @patch("ethotype.verifier.verify", side_effect=[(2,), (0,)])
    def test_skip_corrupt_candidates(self, checker, *_):
        with patch("builtins.print"):
            self.assertEqual(cli.check("rule", "account"), 0)
        checker.assert_called_with("rule", (b"x",), ((),),
                                   (verifier.Claim((0,), TERM, zlib.compress(b"ok")),))

    def test_mirror_serves_snapshot_when_publisher_is_gone(self):
        network = "/key/swarm/psk/1.0.0/\n/base16/\n" + secrets.token_hex(32) + "\n"
        prop, digest = ipfs.cid(b"rule", ipfs.DAG), sha256(b"runtime").hexdigest()
        with node(network) as mirror:
            endpoint = json.loads(run("ipfs", "id", env=mirror))["Addresses"][0]
            with node(network) as publisher, patch.dict(os.environ, publisher, clear=True):
                ipfs._run("swarm", "connect", endpoint)
                keys = ipfs._run("key", "ls", "-l")
                proof = ipfs.put(b"proof bytes")
                root = ipfs.announce(prop, digest, proof)
                self.assertEqual(keys, ipfs._run("key", "ls", "-l"))
                run("ipfs", "pin", "add", root, env=mirror)
            # Only the mirror remains. The fresh reader receives one public CID.
            with node(network) as reader, patch.dict(os.environ, reader, clear=True):
                ipfs._run("swarm", "connect", endpoint)
                os.environ["ETHOTYPE_INDEXES"] = root
                self.assertEqual(list(ipfs.discover(prop, digest)), [proof])
                self.assertEqual(ipfs.get(proof), b"proof bytes")

    def test_two_indexes_leave_shared_node_untouched(self):
        with swarm(indexes=False) as (pub, wallet):
            digest = sha256(b"runtime").hexdigest()
            prop = ipfs.cid(b"rule", ipfs.DAG)
            with patch.dict(os.environ, pub, clear=True):
                first, second = ipfs.put(b"a"), ipfs.put(b"b")
                ipfs._run("name", "publish", f"/ipfs/{first}")
                ipfs._run("files", "cp", "/ipfs/" + first, "/ethotype")
                before = ipfs._text("files", "stat", "--hash", "/")
                owner = ipfs._text("key", "ls", "-l").split()[0]
                a, b = ipfs.init_index(), ipfs.init_index()
                os.environ["ETHOTYPE_PUBLISH_INDEX"] = a
                old = ipfs.announce(prop, digest, first)
                ipfs.announce(prop, digest, second)
                os.environ["ETHOTYPE_PUBLISH_INDEX"] = b
                ipfs.announce(prop, digest, first)
                os.environ["ETHOTYPE_PUBLISH_INDEX"] = owner
                with self.assertRaisesRegex(ipfs.IpfsError, "secondary"):
                    ipfs.announce(prop, digest, second)
                self.assertEqual(ipfs._text("--offline", "name", "resolve", owner), "/ipfs/" + first)
                self.assertEqual(ipfs._text("files", "stat", "--hash", "/"), before)
            with patch.dict(os.environ, wallet, clear=True):
                os.environ["ETHOTYPE_INDEXES"] = f"{a},{b}"
                self.assertEqual(list(ipfs.discover(prop, digest)), [second, first])
                os.environ["ETHOTYPE_INDEXES"] = old
                self.assertEqual(list(ipfs.discover(prop, digest)), [first])
            with patch.dict(os.environ, pub, clear=True):
                ipfs._run("name", "publish", "--key=" + a, f"/ipfs/{first}")
                os.environ["ETHOTYPE_PUBLISH_INDEX"] = a
                with self.assertRaisesRegex(ipfs.IpfsError, "unrelated IPNS"):
                    ipfs.announce(prop, digest, second)

    def test_untrusted_ipns_proof_is_replayed(self):
        # A real provider supplies the right marker and runtime in the header,
        # but the payload is just a number. Only the chain read is stubbed.
        with swarm(publishers=2) as (community, developer, wallet):
            with patch.dict(os.environ, community, clear=True):
                dag.publish_definitions({models.BYTECODE})
                prop = publish_term(TERM)
            with patch.dict(os.environ, developer, clear=True):
                digest = sha256(b"\0").hexdigest()
                bogus = zlib.compress(f"proof-v2 PASS 1 {digest}\nn 1\n".encode())
                proof = ipfs.put(bogus)
                ipfs.announce(prop, digest, proof)
            with patch.dict(os.environ, wallet, clear=True):
                self.assertIn(proof, ipfs.discover(prop, digest))
                with patch.object(cli, "subject", return_value=ethereum.Snapshot(b"\0")), \
                        patch.object(verifier, "verify", wraps=verifier.verify) as checker, patch("builtins.print"):
                    self.assertEqual(cli.check(prop, "0x" + "00"*20), 2)
                    checker.assert_called_once_with(prop, (b"\0",), ((),), (verifier.Claim((0,), TERM, bogus),))

    @patch.dict(os.environ, ETH_RPC_URL="http://localhost")
    def test_large_code_from_rpc_and_file(self):
        code = b"\0" + bytes([255]) * (ethereum.MAX_RUNTIME - 1)
        def reply(result):
            return BytesIO(json.dumps({"jsonrpc": "2.0", "id": 1, "result": result}).encode())
        block = {"number": "0x10", "hash": "0x" + "0a"*32}
        for data in (code, code + b"\x00"):
            text = "0x" + data.hex()
            with patch.object(ethereum, "urlopen", side_effect=[reply(block), reply(text)]), \
                    tempfile.TemporaryDirectory() as work:
                source = Path(work) / "runtime.hex"
                source.write_bytes((text + "\r\n").encode())
                if data == code:
                    self.assertEqual(cli.subject("0x" + 40*"0"),
                                     ethereum.Snapshot(code, "0x" + 40*"0", "0x10", block["hash"]))
                    self.assertEqual(cli.subject(source), ethereum.Snapshot(code))
                else:
                    for target in ("0x" + 40*"0", source):
                        with self.assertRaises(ValueError):
                            cli.subject(target)
        for bad in ("0x", "0x1", "00", "0x0 0", "0xzz"):
            with self.assertRaises(ValueError):
                ethereum.runtime(bad)
