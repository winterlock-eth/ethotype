"""Public reads with no Kubo, synthetic HTTPS responses, and real Kubo index encodings."""
from contextlib import redirect_stdout, redirect_stderr
from hashlib import sha256
from io import BytesIO, StringIO
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from ethotype import cli, gateway, identity, ipfs
from integration.local import swarm

TERM = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n"
ROOT = identity.predicate(TERM)
RULE = ipfs.cid(ROOT, ipfs.DAG)
DIGEST = sha256(b"\0").hexdigest()
KEY = ipfs.cid(ipfs.marker(RULE, DIGEST))
PROOF = ipfs.cid(b"evidence")


class Response(BytesIO):
    def __init__(self, data, status=200, root="", length=None):
        super().__init__(data)
        self.status, self.root, self.length = status, root, length

    def getheader(self, name, default):
        return self.root if name == "X-Ipfs-Roots" else default


class PublicReader(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.dict(os.environ, {"ETHOTYPE_GATEWAYS": "https://one.test,https://two.test"}, clear=True))
        gateway._cached.cache_clear()
        self.addCleanup(gateway._cached.cache_clear)
        self.kubo = self.enterContext(patch.object(ipfs, "_run", side_effect=AssertionError("unexpected Kubo")))
        self.connect = self.enterContext(patch.object(gateway, "HTTPSConnection"))
        self.http = self.connect.return_value

    def test_gateway_fallback_and_cache_only_verified_data(self):
        for bad in (TimeoutError(), Response(b"redirect", 302), Response(b"missing", 404),
                    Response(b"tampered", root=ipfs.cid(b"tampered")), Response(b"x" * 129),
                    Response(b"", length=129)):
            with self.subTest(bad=bad):
                gateway._cached.cache_clear()
                self.connect.reset_mock()
                self.http.getresponse.side_effect = [bad, Response(ROOT)]
                self.assertEqual(ipfs.get(RULE, 128), ROOT)
                self.assertEqual(ipfs.get(RULE, 128), ROOT)
                self.assertEqual([x.args[0] for x in self.connect.call_args_list], ["one.test", "two.test"])
                self.http.request.assert_called_with("GET", f"/ipfs/{RULE}?format=raw", headers=gateway.HEADERS)
                self.assertEqual(self.http.close.call_count, 2)

    def test_cache_respects_smaller_budget_and_opt_out(self):
        self.http.getresponse.side_effect = [Response(ROOT) for _ in range(5)]
        self.assertEqual(ipfs.get(RULE), ROOT)
        with self.assertRaisesRegex(ipfs.IpfsError, "oversized"):
            ipfs.get(RULE, 8)
        os.environ["ETHOTYPE_NO_CACHE"] = "1"
        for _ in range(2):
            self.assertEqual(ipfs.get(RULE), ROOT)
        self.assertEqual(self.connect.call_count, 5)

    def test_reject_invalid_settings_before_connect(self):
        for value in ("", "http://host", "https://alice@host", "https://host/path",
                      "https://host:99999", "https://host?key=value", ",".join(["https://one.test"] * 5)):
            with patch.dict(os.environ, ETHOTYPE_GATEWAYS=value), self.assertRaises(ipfs.IpfsError):
                ipfs.get(RULE)
        self.connect.assert_not_called()

    def test_publish_needs_kubo_before_retrieval_or_compilation(self):
        self.kubo.side_effect = ipfs.IpfsError("missing")
        with patch("sys.argv", ["ethotype", "publish", "proof", RULE, "runtime.hex", "--lean", "Proof.lean"]), \
                patch.object(cli, "lean") as lean, self.assertRaisesRegex(ipfs.IpfsError, "ethotype prove"):
            cli.main()
        lean.assert_not_called()
        self.connect.assert_not_called()

    def test_private_repository_never_falls_back_to_public_http(self):
        self.kubo.side_effect = ipfs.IpfsError("unavailable")
        for env in ({"IPFS_PATH": "/private"}, {"LIBP2P_FORCE_PNET": "1"}):
            with patch.dict(os.environ, env):
                with self.assertRaisesRegex(ipfs.IpfsError, "unavailable"):
                    ipfs.get(RULE)
                self.assertEqual(list(ipfs.discover(RULE, DIGEST)), [])
        self.connect.assert_not_called()

    def test_wrong_certificate_returns_unknown_without_replay(self):
        self.http.getresponse.side_effect = [Response(ROOT), Response(TERM), Response(b"wrong"), Response(b"wrong")]
        with tempfile.TemporaryDirectory() as work, patch.object(cli.verifier, "verify") as verify, \
                redirect_stdout(StringIO()) as out, redirect_stderr(StringIO()):
            target = Path(work) / "runtime.hex"
            target.write_text("00")
            self.assertEqual(cli.check(RULE, target, PROOF, json_output=True), 2)
            result = json.loads(out.getvalue())
            self.assertEqual(result["verdict"], "UNKNOWN")
            self.assertIn("CID mismatch", result["reason"])
            verify.assert_not_called()

    def test_mutable_name_is_only_a_hint(self):
        name = "k51" + "a" * 59
        data = b"\xa2\x66format\x6cpcc-index-v1\x78\x3b" + KEY.encode() + identity.link(PROOF)
        self.http.getresponse.side_effect = [Response(data, root=ipfs.cid(data, ipfs.DAG)),
                                             Response(data, root=RULE), Response(data)]
        os.environ["ETHOTYPE_INDEXES"] = name
        self.assertEqual(list(ipfs.discover(RULE, DIGEST)), [PROOF])
        with self.assertRaisesRegex(ipfs.IpfsError, "CID mismatch"):
            list(ipfs.discover(RULE, DIGEST))

    def test_reject_malformed_snapshot_and_continue(self):
        item = b"\x78\x3b" + KEY.encode() + identity.link(PROOF)
        prefix = b"\x66format\x6cpcc-index-v1"
        good = b"\xa2" + prefix + item
        for bad in (good[:-1], good+b"x", b"\xa3"+prefix+item*2, good[:-41]+identity.link(RULE)):
            os.environ["ETHOTYPE_INDEXES"] = f"{ipfs.cid(bad, ipfs.DAG)},{ipfs.cid(good, ipfs.DAG)}"
            self.http.getresponse.side_effect = [Response(bad), Response(good)]
            self.assertEqual(list(ipfs.discover(RULE, DIGEST)), [PROOF])
            gateway._cached.cache_clear()


class IndexFormats(unittest.TestCase):
    def test_real_kubo_indexes_match_https_lookup(self):
        with swarm(indexes=False) as (node, _), patch.dict(os.environ, node, clear=True):
            proof = ipfs.put(b"evidence")
            index = ipfs.announce(RULE, DIGEST, proof)
            ipfs._run("files", "cp", "--parents", "/ipfs/" + proof, "/proofs/" + KEY)
            unix = ipfs._text("files", "stat", "--hash", "/proofs")
            samples = [ipfs.get(index), ipfs._run("block", "get", unix)]
            entries = {KEY: {"/": proof}}
            for n in (23, 255):
                entries.update({ipfs.cid(str(i).encode()): {"/": proof} for i in range(n)})
                samples.append(ipfs.get(ipfs._snapshot(entries)))
        for data, codec in zip(samples, [ipfs.DAG, ipfs.PB, ipfs.DAG, ipfs.DAG], strict=True):
            with patch.dict(os.environ, {"ETHOTYPE_INDEXES": ipfs.cid(data, codec)}, clear=True), \
                    patch.object(gateway, "_request", return_value=(data, "")):
                self.assertEqual(list(ipfs.discover(RULE, DIGEST)), [PROOF])
                self.assertEqual(list(ipfs.discover(RULE, "00"*32)), [])
