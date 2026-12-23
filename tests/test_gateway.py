"""Public reads with no Kubo, synthetic HTTPS responses, and real Kubo index encodings."""
from contextlib import redirect_stdout, redirect_stderr
from hashlib import sha256
from io import BytesIO, StringIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from threading import Event
import time
import unittest
from unittest.mock import Mock, patch

from ethotype import cache, cli, gateway, identity, ipfs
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
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.blocks = self.home / "ethotype/blocks"
        self.enterContext(patch.dict(os.environ, {"ETHOTYPE_GATEWAYS": "https://one.test,https://two.test",
                                                  "XDG_CACHE_HOME": str(self.home)}, clear=True))
        gateway._cached.cache_clear()
        self.addCleanup(gateway._cached.cache_clear)
        self.kubo = self.enterContext(patch.object(ipfs, "_run", side_effect=AssertionError("unexpected Kubo")))
        self.connect = self.enterContext(patch.object(gateway, "HTTPSConnection"))
        self.http = self.connect.return_value

    def forget(self):
        gateway._cached.cache_clear()
        shutil.rmtree(self.blocks, ignore_errors=True)

    def hosts(self):
        return [call.args[0] for call in self.connect.call_args_list]

    def test_slow_gateway_brings_in_the_next_and_first_verified_answer_wins(self):
        release = Event()
        self.addCleanup(release.set)

        def connect(answers):
            def open_host(host, timeout):
                conn = Mock()
                conn.getresponse.side_effect = lambda: answers[host]()
                return conn
            self.connect.side_effect = open_host

        def stuck():
            release.wait(30)
            return Response(ROOT)

        with patch.object(gateway, "HEAD_START", 0.05):
            connect({"one.test": stuck, "two.test": lambda: Response(ROOT)})
            start = time.monotonic()
            self.assertEqual(ipfs.get(RULE), ROOT)
            self.assertLess(time.monotonic() - start, 10)
            self.assertEqual(self.hosts(), ["one.test", "two.test"])
            # A fast wrong answer never beats a slow right one.
            self.forget()

            def late():
                time.sleep(0.2)
                return Response(ROOT)
            connect({"one.test": late, "two.test": lambda: Response(b"tampered")})
            self.assertEqual(ipfs.get(RULE), ROOT)
        # The preferred gateway is the only one asked when it answers in time.
        self.forget()
        self.connect.reset_mock()
        connect({"one.test": lambda: Response(ROOT), "two.test": lambda: Response(ROOT)})
        self.assertEqual(ipfs.get(RULE), ROOT)
        self.assertEqual(self.hosts(), ["one.test"])

    def test_our_request_limit_names_the_service_once_and_the_next_gateway_answers(self):
        self.addCleanup(gateway._over_limit.cache_clear)
        for host, status, notices in (("ipfs.winterlock.app", 429, 1), ("ipfs.winterlock.app", 503, 0), ("one.test", 429, 0)):
            gateway._over_limit.cache_clear()
            with patch.dict(os.environ, ETHOTYPE_GATEWAYS=f"https://{host},https://two.test"), \
                    redirect_stdout(StringIO()) as out, redirect_stderr(StringIO()) as err:
                for _ in range(2):
                    self.forget()
                    self.http.getresponse.side_effect = [Response(b"", status), Response(ROOT)]
                    self.assertEqual(ipfs.get(RULE), ROOT)
            self.assertEqual(err.getvalue().count("https://ethotype.winterlock.app"), notices, (host, status))
            self.assertEqual(out.getvalue(), "")

    def test_unexpected_error_is_reported_instead_of_waiting_forever(self):
        self.http.getresponse.side_effect = RuntimeError("bug")
        with self.assertRaisesRegex(RuntimeError, "bug"):
            ipfs.get(RULE)

    def test_blocks_on_disk_are_checked_before_every_use(self):
        saved = self.blocks / RULE

        def read(connections, **env):
            """A new process starts with an empty memory cache."""
            gateway._cached.cache_clear()
            self.connect.reset_mock()
            self.http.getresponse.side_effect = [Response(ROOT)]
            with patch.dict(os.environ, env):
                self.assertEqual(ipfs.get(RULE), ROOT)
            self.assertEqual(self.connect.call_count, connections)

        read(1, ETHOTYPE_NO_CACHE="1")
        self.assertFalse(self.blocks.exists())
        read(1)
        self.assertEqual(self.blocks.stat().st_mode & 0o777, 0o700)
        read(0)
        read(1, ETHOTYPE_NO_CACHE="1")
        for bad in (b"tampered", b"", ROOT + b"x"):
            saved.write_bytes(bad)
            read(1)
            self.assertEqual(saved.read_bytes(), ROOT)
        # Never follow a link, wait on a pipe or use a folder others can reach.
        target = self.home / "elsewhere"
        target.write_bytes(ROOT)
        saved.unlink()
        saved.symlink_to(target)
        read(1)
        self.assertFalse(saved.is_symlink())
        saved.unlink()
        os.mkfifo(saved)
        read(1)
        self.blocks.chmod(0o755)
        read(1)
        self.blocks.chmod(0o700)
        # Bad data and a private node's reads never reach the folder.
        self.forget()
        self.http.getresponse.side_effect = [Response(b"bad"), Response(b"bad")]
        with self.assertRaises(ipfs.IpfsError):
            ipfs.get(RULE)
        self.kubo.side_effect = None
        self.kubo.return_value = ROOT
        with patch.dict(os.environ, IPFS_PATH="/private"):
            self.assertEqual(ipfs.get(RULE), ROOT)
        self.assertFalse(self.blocks.exists())

    def test_disk_cache_drops_the_oldest_blocks(self):
        with patch.object(cache, "MAX_BLOCKS", 250):
            for n, name in enumerate(("a", "b", "c")):
                cache.save_block(name, b"x" * 100)
                if (self.blocks / name).exists():
                    os.utime(self.blocks / name, (n + 1, n + 1))
        self.assertEqual(sorted(x.name for x in self.blocks.iterdir()), ["b", "c"])
        self.assertIsNone(cache.load_block("b", 99))
        self.assertEqual(cache.load_block("b", 100), b"x" * 100)

    def test_gateway_fallback_and_cache_only_verified_data(self):
        for bad in (TimeoutError(), Response(b"redirect", 302), Response(b"missing", 404),
                    Response(b"tampered", root=ipfs.cid(b"tampered")), Response(b"x" * 129),
                    Response(b"", length=129)):
            with self.subTest(bad=bad):
                self.forget()
                self.connect.reset_mock()
                self.http.getresponse.side_effect = [bad, Response(ROOT)]
                self.assertEqual(ipfs.get(RULE, 128), ROOT)
                self.assertEqual(ipfs.get(RULE, 128), ROOT)
                self.assertEqual(self.hosts(), ["one.test", "two.test"])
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

    def test_a_node_that_is_not_configured_is_never_used(self):
        # A working ipfs program and the default repository exist, but nobody mentioned them to Ethotype.
        called = self.home / "called"
        (self.home / ".ipfs").mkdir()
        (self.home / "ipfs").write_text(f'#!/bin/sh\ntouch "{called}"\n')
        (self.home / "ipfs").chmod(0o755)
        catalog = self.home / "choices.toml"
        catalog.write_text(f'[properties]\nrule = "{RULE}"\n')
        env = {"HOME": str(self.home), "PATH": f"{self.home}{os.pathsep}{os.defpath}"}
        for command in (["publish", "catalog", str(catalog)], ["init", "--index"]):
            for path, answer in ((None, "none is configured"), (str(self.home / ".ipfs"), "")):
                called.unlink(missing_ok=True)
                result = subprocess.run([sys.executable, "-IB", identity.ROOT / "__main__.py", *command], cwd=self.home,
                                        env=env | ({"IPFS_PATH": path} if path else {}), capture_output=True, text=True, timeout=60)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn(answer, result.stderr)
                self.assertEqual(called.exists(), path is not None, command)
        self.http.getresponse.side_effect = [Response(ROOT)]
        self.assertEqual(ipfs.get(RULE), ROOT)
        self.kubo.assert_not_called()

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
                patch.object(cli.toolchain, "require"), \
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
            self.forget()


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
        home = self.enterContext(tempfile.TemporaryDirectory())
        for data, codec in zip(samples, [ipfs.DAG, ipfs.PB, ipfs.DAG, ipfs.DAG], strict=True):
            with patch.dict(os.environ, {"ETHOTYPE_INDEXES": ipfs.cid(data, codec), "XDG_CACHE_HOME": home}, clear=True), \
                    patch.object(gateway, "_request", return_value=(data, "")):
                self.assertEqual(list(ipfs.discover(RULE, DIGEST)), [PROOF])
                self.assertEqual(list(ipfs.discover(RULE, "00"*32)), [])
