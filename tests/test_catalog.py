"""Catalog and resolver tests. All domain answers are local fixtures."""
from contextlib import chdir, redirect_stderr, redirect_stdout
from io import BytesIO, StringIO
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch, Mock

from ethotype import catalog, cli, display, domains, ens, ethereum, ipfs, library, property_dag
from integration.local import PATH

TERM = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n"
CID = ipfs.cid(property_dag.predicate(TERM), ipfs.DAG)
NEXT = ipfs.cid(property_dag.predicate(TERM.replace(b"True", b"False")), ipfs.DAG)
SNAPSHOT = ipfs.cid(catalog.canonical({"exit": CID}))
DOMAIN = "example.org"
TXT = domains.record(DOMAIN, SNAPSHOT).replace(" IN ", " ")


class Catalog(unittest.TestCase):
    def test_listing_presents_usable_names_without_adoption(self):
        raw = catalog.canonical({"exit": CID})
        with tempfile.TemporaryDirectory() as work, chdir(work), redirect_stderr(StringIO()), \
                patch.dict(os.environ, XDG_CACHE_HOME=work), \
                patch.object(domains, "resolve", return_value=SNAPSHOT), \
                patch.object(ipfs, "get", return_value=raw):
            for source in (DOMAIN, SNAPSHOT):
                output = StringIO()
                with patch("sys.argv", ["ethotype", "list", source]), redirect_stdout(output):
                    cli.main()
                ref, key = output.getvalue().split()
                self.assertEqual(ref, source + "/exit")
                self.assertEqual(cli.resolve(ref, browse=True), (key, None))
                json_out = StringIO()
                with patch("sys.argv", ["ethotype", "list", source, "--json"]), redirect_stdout(json_out):
                    cli.main()
                self.assertEqual(json_out.getvalue().strip().encode(), raw)
            self.assertFalse(catalog.FILE.exists())
            for action in ("show", "fetch"):
                with patch("sys.argv", ["ethotype", action, "exit"]), \
                        self.assertRaisesRegex(ValueError, "DOMAIN/exit.*ethotype add"):
                    cli.main()

    def test_fetch_terminal_receipt_and_exact_redirected_bytes(self):
        raw = property_dag.predicate(TERM)
        with patch("sys.argv", ["ethotype", "fetch", "--raw", CID]), patch.object(ipfs, "get", return_value=raw):
            output = StringIO()
            with redirect_stdout(output), patch.object(output, "isatty", return_value=True):
                cli.main()
            self.assertIn(f"{len(raw)} bytes for {CID}", output.getvalue())
            self.assertIn("No file saved", output.getvalue())
            self.assertIn("> property.cbor", output.getvalue())
            stream = Mock(buffer=BytesIO())
            stream.isatty.return_value = False
            with redirect_stdout(stream):
                cli.main()
            self.assertEqual(stream.buffer.getvalue(), raw)
            stream.write.assert_not_called()

    def test_strict_catalog(self):
        for bad in [{}, [], {"x": "not a CID"}, {"-x": CID}, {"test/name": CID},
                    {"x\n": CID}, {"x" * 64: CID}, {CID: CID},
                    {f"x{i}": CID for i in range(512)}]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                catalog.validate(bad)
        raw = catalog.canonical({"x": CID})
        for bad in (raw + b"\n", b'{"x":"' + CID.encode() + b'",' + raw[1:]):
            with patch.object(ipfs, "get", return_value=bad), self.assertRaises(ValueError):
                catalog.load(ipfs.cid(bad), None)
        with patch.object(ipfs, "get", return_value=raw), redirect_stderr(StringIO()):
            self.assertEqual(catalog.lookup(ipfs.cid(raw) + "/x", None), CID)
            with self.assertRaises(ValueError):
                catalog.lookup(ipfs.cid(raw) + "/y", None)

    def test_descriptions_and_indexes(self):
        index = ipfs.cid(b"index", ipfs.DAG)
        note = {"summary": "Can the owner leave?", "details": "Within 48 hours."}
        full = catalog.Catalog({"exit": CID, "other": NEXT}, {"exit": note}, (index,))
        raw = full.raw()
        self.assertEqual(catalog.decode(raw), full)
        self.assertIn(b'"format":"pcc-catalog-v1"', raw)
        # A plain map stays exactly what it was, also with a rule named format.
        for plain in ({"exit": CID}, {"format": CID}):
            self.assertEqual(catalog.decode(catalog.canonical(plain)), catalog.Catalog(plain))
        for summary in ("", "x" * 161, "two\nlines", "\x1b[31mred", "\u202eback", 7, None):
            with self.subTest(summary=summary), self.assertRaises(ValueError):
                catalog.Catalog({"exit": CID}, {"exit": {"summary": summary}})
        for notes, indexes in (({"gone": note}, ()), ({"exit": {}}, ()), ({"exit": {"verdict": "PASS"}}, ()),
                               ({}, ("example.org",)), ({}, (SNAPSHOT,)), ({}, (index,) * 5)):
            with self.subTest(notes=notes, indexes=indexes), self.assertRaises(ValueError):
                catalog.Catalog({"exit": CID}, notes, indexes)
        for bad in (raw + b"\n", raw.replace(b"pcc-catalog-v1", b"pcc-catalog-v2"),
                    raw.replace(b'"indexes":["' + index.encode() + b'"],', b""), raw.replace(b'"cid"', b'"key"'),
                    raw.replace(b'"properties":{', b'"properties":[').replace(b"}}}", b"}]}")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                catalog.decode(bad)

    def test_descriptions_from_toml_reach_readers(self):
        index = ipfs.cid(b"index", ipfs.DAG)
        text = (f'indexes = ["{index}"]\n[properties]\nplain = "{NEXT}"\n'
                f'exit = {{ cid = "{CID}", source = "example.org", summary = "Can the owner leave?" }}\n')
        with tempfile.TemporaryDirectory() as work, chdir(work), redirect_stderr(StringIO()), \
                patch.dict(os.environ, XDG_CACHE_HOME=work, ETHOTYPE_NO_CACHE="0"), patch.object(library, "_seen", {}):
            catalog.FILE.write_text(text)
            source = catalog.described()
            self.assertEqual(source, catalog.Catalog({"plain": NEXT, "exit": CID},
                                                     {"exit": {"summary": "Can the owner leave?"}}, (index,)))
            catalog.edit("example.org", "exit", NEXT, update=True)  # Adoption keeps the rest of the file.
            self.assertEqual(catalog.described().indexes, (index,))
            catalog.FILE.unlink()
            raw = source.raw()
            with patch.object(domains, "resolve", return_value=ipfs.cid(raw)), patch.object(ipfs, "get", return_value=raw):
                for command in ("list", "show"):
                    output = StringIO()
                    with patch("sys.argv", ["ethotype", command, DOMAIN]), redirect_stdout(output), \
                            patch.object(output, "isatty", return_value=True):
                        cli.main()
                    self.assertIn(f"{DOMAIN}/exit   {CID}\n  Can the owner leave?\n", output.getvalue())
                with self.assertRaisesRegex(ValueError, "Did you mean exit"):
                    cli.resolve(DOMAIN + "/exitt")
            self.assertEqual(library.indexes()[0], (index,))
            library._seen.clear()  # A later command finds the remembered copy.
            self.assertEqual(library.about(CID), (DOMAIN, {"summary": "Can the owner leave?"}))
            self.assertEqual(library.about(NEXT), (None, {}))
            named, known = library.indexes()
            self.assertEqual(named, ())
            self.assertEqual(known[-1], index)
            self.assertEqual(len(known), 2)  # The installed one comes first.
            overview = display.overview(TERM, DOMAIN + "/exit", *library.about(CID))
            self.assertIn("Can the owner leave?\nThis description comes from example.org.", overview)

    def test_local_tracking(self):
        cwd = Path.cwd()
        with tempfile.TemporaryDirectory() as work:
            os.chdir(work)
            try:
                catalog.FILE.write_text(f'# chosen locally\n[properties]\nfirst = "{CID}"\n')
                catalog.edit(DOMAIN, "second", CID)
                saved = catalog.FILE.read_bytes()
                with self.assertRaises(ValueError):
                    catalog.edit(DOMAIN, "second", NEXT)
                with self.assertRaises(ValueError):
                    catalog.edit("other.org", "second", NEXT, update=True)
                self.assertEqual(catalog.FILE.read_bytes(), saved)
                catalog.edit(DOMAIN, "second", NEXT, update=True)
                self.assertIn("# chosen locally", catalog.FILE.read_text())
                self.assertEqual(catalog.local(), ({"first": CID, "second": NEXT},
                                                  {"second": DOMAIN}))
            finally:
                os.chdir(cwd)

    def test_reviewed_cid_required(self):
        with patch.object(catalog, "lookup", return_value=NEXT), patch.object(catalog, "edit") as edit:
            with self.assertRaisesRegex(ValueError, "reviewed CID"):
                cli.track("example.org/exit", False, CID)
            edit.assert_not_called()

    @patch.object(shutil, "which", lambda name, **_: f"/usr/bin/{name}")
    @patch.object(domains.dnssec, "lookup", lambda query, server: None)
    def test_dns(self):
        # delv itself never runs here. test_dnssec covers machines where it is missing or broken.
        def read(text, browse=False):
            response = subprocess.CompletedProcess([], 0, stdout=text.encode())
            with patch.object(subprocess, "run", return_value=response):
                return domains.resolve(DOMAIN, None, browse=browse)
        valid = "; fully validated\n" + TXT
        self.assertEqual(read(valid), SNAPSHOT)
        self.assertEqual(read(valid.replace(SNAPSHOT, SNAPSHOT[:30] + '" "' + SNAPSHOT[30:])), SNAPSHOT)
        unsigned = "; unsigned answer\n" + TXT
        with redirect_stderr(StringIO()) as warnings:
            self.assertEqual(read(unsigned, True), SNAPSHOT)
            self.assertIn("unsigned", warnings.getvalue())
        for bad in (unsigned, TXT, valid + "\n" + TXT, valid.replace("/ipfs/", "/ipns/"),
                    valid.replace(SNAPSHOT, SNAPSHOT + "/file"), valid.replace(DOMAIN, "wrong.org"),
                    "; fully validated\n; unsigned answer\n" + TXT):
            with self.assertRaises(ValueError):
                read(bad)
        # A resolver that drops signatures must not end the lookup or weaken the check.
        broken, valid_reply, unsigned_reply = "", valid, unsigned
        missing = "; negative response, fully validated\n"
        public = "@" + domains.PUBLIC_DNS

        def ask(replies, browse=False, **env):
            results = [reply if isinstance(reply, Exception) else
                       subprocess.CompletedProcess([], 0, stdout=reply.encode()) for reply in replies]
            clean = {k: v for k, v in os.environ.items()
                     if k not in ("ETHOTYPE_DNS_SERVER", "IPFS_PATH", "LIBP2P_FORCE_PNET")}
            with patch.dict(os.environ, clean | env, clear=True), redirect_stderr(StringIO()), \
                    patch.object(subprocess, "run", side_effect=results) as run:
                try:
                    found = domains.resolve(DOMAIN, None, browse=browse)
                except ValueError as err:
                    found = str(err)
            return found, [next((a for a in call.args[0] if a.startswith("@")), None) for call in run.call_args_list]

        timeout = subprocess.TimeoutExpired("delv", 12)
        self.assertEqual(ask([valid_reply]), (SNAPSHOT, [None]))
        for first in (broken, TXT, timeout):
            self.assertEqual(ask([first, valid_reply]), (SNAPSHOT, [None, public]))
        for second, reason in ((broken, "No validated"), (TXT, "No validated"), (timeout, "No validated"),
                               (unsigned_reply, "Unsigned"), (missing, "No catalog")):
            found, servers = ask([broken, second])
            self.assertIn(reason, found)
            self.assertEqual(servers, [None, public])
        # A signed "no such record" is final. Private mode and an explicit choice stay private.
        self.assertIn("No catalog", ask([missing])[0])
        for env, server in (({"ETHOTYPE_DNS_SERVER": "192.0.2.1"}, "@192.0.2.1"), ({"IPFS_PATH": "/x"}, None),
                            ({"LIBP2P_FORCE_PNET": "1"}, None)):
            found, servers = ask([broken], **env)
            self.assertIn("No validated", found)
            self.assertEqual(servers, [server])
        for domain in ("test", "example.org.", "@server.org", "bad..name", "a/" + DOMAIN,
                       "127.0.0.1", "xn--test.eth", "-a.org", "XX.eth", "a"*64 + ".com"):
            with self.assertRaises(ValueError):
                domains.name(domain)

    @unittest.skipUnless(shutil.which("cast", path=PATH), "Foundry unavailable")
    def test_keccak_matches_foundry(self):
        for size in (0, 1, 31, 135, 136, 137, 272, 1000):
            data = os.urandom(size)
            expected = subprocess.check_output(["cast", "keccak", "0x" + data.hex()], env={"PATH": PATH}, text=True)
            self.assertEqual("0x" + ens.keccak256(data).hex(), expected.strip())

    @patch.dict(os.environ, PATH="/nowhere", ENS_RPC_URL="http://localhost")
    def test_ens(self):
        def word(n):
            return n.to_bytes(32, "big")
        def encode(data):
            return word(len(data)) + data + bytes(-len(data) % 32)
        content = bytes.fromhex(domains.record("example.eth", SNAPSHOT).split("0x")[1][:-1])
        def response(payload):
            return "0x" + (word(64) + word(123) + encode(word(32) + encode(payload))).hex()
        rpc = Mock(side_effect=["0x1", response(content)])
        self.assertEqual(domains.resolve("example.eth", rpc), SNAPSHOT)
        method, params, url = rpc.call_args.args
        self.assertEqual((method, url), ("eth_call", "http://localhost"))
        name = encode(b"\x03pcc\x07example\x03eth\0")
        request = encode(bytes.fromhex("bc1c58d1" +
            "80951d4f1b0705529d5d0a6f89c2937990b5687ecd3bcf6a9e5322600378e481"))
        data = "0x9061b923" + (word(64) + word(64 + len(name)) + name + request).hex()
        self.assertEqual(params, [{"to": ens.UNIVERSAL, "data": data}, "latest"])
        # Another chain's endpoint is no reason to fail, but an explicit ENS endpoint must be right.
        for chain, used in (("0x1", "http://node"), ("0x2105", ethereum.PUBLIC)):
            rpc = Mock(side_effect=[chain, response(content)])
            with patch.dict(os.environ, ENS_RPC_URL="", ETH_RPC_URL="http://node"):
                self.assertEqual(domains.resolve("example.eth", rpc), SNAPSHOT)
            self.assertEqual(rpc.call_args.args[2], used)
        rpc = Mock(return_value=response(content))
        with patch.dict(os.environ, ENS_RPC_URL="", ETH_RPC_URL=""):
            self.assertEqual(domains.resolve("example.eth", rpc), SNAPSHOT)
        rpc.assert_called_once_with("eth_call", params, ethereum.PUBLIC)
        with self.assertRaisesRegex(ValueError, "No catalog is published at pcc.example.eth"):
            domains.resolve("example.eth", Mock(side_effect=["0x1", response(b"")]))
        whole = response(content)
        for calls in (["0x5"], ["0x1", "0x"], ["0x1", whole[:200]], ["0x1", "0x" + "ff" * 64], ["0x1", whole[:-64]],
                      ["0x1", response(b"\xe5" + content[1:])]):
            with self.assertRaises(ValueError):
                domains.resolve("example.eth", Mock(side_effect=calls))

    def test_catalog_verdict(self):
        for other in (0, 1, 2):
            with patch.object(catalog, "load", return_value=catalog.Catalog({"a": CID, "b": NEXT, "c": CID})), \
                    patch.object(cli, "subject", return_value=ethereum.Snapshot(b"code")) as deployed, \
                    patch.object(cli, "verdict", side_effect=[(0, "PASS"), (other, "test")]) as verify, \
                    patch("builtins.print"):
                self.assertEqual(cli.check_all(DOMAIN, "0x00"), other)
                deployed.assert_called_once()
                self.assertEqual(verify.call_count, 2)
                verify.assert_called_with(NEXT, deployed.return_value, None, used=set(), ref="b")

    def test_publish_retains_and_omits_sources(self):
        with patch.object(ipfs, "put", side_effect=ipfs.cid) as put, redirect_stderr(StringIO()), \
                patch.object(cli, "lean") as inspect:
            key = cli.publish_catalog(catalog.Catalog({"exit": CID}), {CID: TERM}, DOMAIN)
            inspect.assert_called_once_with("inspect", TERM)
            put.assert_any_call(TERM)
            put.assert_any_call(property_dag.index(property_dag.models.BYTECODE), ipfs.DAG)
            put.assert_any_call(property_dag.predicate(TERM), ipfs.DAG)
            self.assertEqual(key, ipfs.cid(catalog.canonical({"exit": CID})))

    def test_check_inputs(self):
        def run(*args):
            with patch("sys.argv", ["ethotype", "check", *args]), redirect_stderr(StringIO()):
                return cli.main()
        address = "0x" + "01" * 20
        path = Path(__file__).resolve().parents[1] / "tests/contracts/runtime/PhoneFirst.hex"
        proof = ipfs.cid(b"proof")
        with patch.object(cli, "check", return_value=0) as check, \
                patch.object(cli, "check_all", return_value=0) as check_all:
            for args in [(CID,), (CID, address, str(path)), (CID, address, "--runtime", str(path)),
                         ("--local", address, "--proof", proof), (DOMAIN, address, "--proof", proof),
                         ("--catalog", SNAPSHOT, "--runtime", str(path), "--proof", proof),
                         (CID, address, "--proof", CID), ("--catalog", CID, address)]:
                with self.subTest(args=args), self.assertRaises(SystemExit) as exc:
                    run(*args)
                self.assertEqual(exc.exception.code, 64)
            check.assert_not_called()
            check_all.assert_not_called()
            for opts, target in [((address,), address), ((str(path),), path), (("--runtime", str(path)), path)]:
                self.assertEqual(run(CID, *opts, "--proof", proof), 0)
                check.assert_called_with(CID, target, proof, {}, local=None, json_output=False, ref=CID)
                for args, source in [(("--local",), None), ((DOMAIN,), DOMAIN),
                                     (("--catalog", SNAPSHOT), SNAPSHOT)]:
                    self.assertEqual(run(*args, *opts), 0)
                    check_all.assert_called_with(source, target, {})
