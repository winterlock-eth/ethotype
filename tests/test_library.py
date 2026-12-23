"""Offline catalog and fetched directory discovery from clean working directories."""
from contextlib import chdir, redirect_stderr, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from ethotype import bundle, catalog, cli, domains, identity, ipfs, library, property_dag

RULE = b"predicate-v1\nc Demo.Code\nc True\nl 0 1\n"
KEY = identity.property_id(RULE)
NEXT = identity.property_id(RULE.replace(b"True", b"False"))


class Library(unittest.TestCase):
    def setUp(self):
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(chdir(self.home))
        self.enterContext(patch.dict(os.environ, XDG_CACHE_HOME=str(self.home / "cache"), ETHOTYPE_NO_CACHE="0"))
        self.enterContext(redirect_stderr(StringIO()))
        self.enterContext(patch.object(ipfs, "_run", side_effect=AssertionError("unexpected IPFS access")))
        self.enterContext(patch.object(domains, "resolve", side_effect=AssertionError("unexpected DNS or ENS")))

    def invoke(self, *args):
        buf = StringIO()
        with patch("sys.argv", ["ethotype", *args]), redirect_stdout(buf):
            self.assertEqual(cli.main(), 0)
        return buf.getvalue()

    def overview(self):
        return json.loads(self.invoke("list", "--all", "--json"))

    def test_starter_and_local_scope(self):
        info = self.overview()
        self.assertEqual(info, json.loads(self.invoke("list", "--json")))
        self.assertEqual(info["fetched"], [])
        self.assertEqual(info["catalogs"]["winterlock.app"]["source"], "bundled")
        self.assertEqual(len(info["catalogs"]["winterlock.app"]["properties"]), 3)
        self.assertFalse(library.directory().exists())
        with self.assertRaisesRegex(ValueError, "ethotype add"):
            cli.resolve("right-to-exit")
        catalog.FILE.write_text(f'[properties]\nmy-rule = "{KEY}"\n')
        self.assertEqual(json.loads(self.invoke("list", "--json")), {"my-rule": KEY})
        self.assertEqual(self.overview(), info)
        self.assertNotIn("winterlock.app", self.invoke("list"))
        with patch.object(library, "SNAPSHOT", self.home / "missing"):
            self.assertIn("winterlock.app", self.invoke("list", "--all"))

    def test_refresh_new_domains_without_using_stale_cache_for_lookup(self):
        for domain in ("example.org", "alice.eth", "winterlock.app"):
            raw = catalog.canonical({"rule": KEY})
            with patch.object(domains, "resolve", return_value=ipfs.cid(raw)), \
                    patch.object(ipfs, "get", return_value=raw):
                self.assertEqual(self.invoke("id", domain + "/rule").strip(), KEY)
            self.assertEqual(self.overview()["catalogs"][domain],
                             dict(source="cached", properties={"rule": KEY}))
        with tempfile.TemporaryDirectory() as other, chdir(other):
            self.assertIn("alice.eth/rule", self.invoke("list"))
            raw = catalog.canonical({"new": NEXT})
            with patch.object(domains, "resolve", return_value=ipfs.cid(raw)), \
                    patch.object(ipfs, "get", return_value=raw):
                self.invoke("list", "example.org")
                self.invoke("list", ipfs.cid(raw))
            with patch.object(domains, "resolve", side_effect=ValueError("offline")):
                with self.assertRaisesRegex(ValueError, "offline"):
                    cli.resolve("example.org/new")
            with patch.object(domains, "resolve", return_value=ipfs.cid(b"{}")), \
                    patch.object(ipfs, "get", return_value=b"{}"):
                with self.assertRaises(ValueError):
                    self.invoke("list", "example.org")
            info = self.overview()
            self.assertEqual(len(info["catalogs"]), 3)
            self.assertEqual(info["catalogs"]["example.org"]["properties"], {"new": NEXT})

    def test_fetched_paths_renames_and_deletion(self):
        with patch.object(catalog, "lookup", return_value=KEY), \
                patch.object(property_dag, "fetch", return_value=RULE), \
                patch.object(property_dag, "definitions", return_value=bundle.definitions(RULE)), \
                patch.object(cli, "lean", return_value="True"):
            self.invoke("fetch", "example.org/test", "--out", "my copy")
        self.assertIn(f"cd '{self.home}/my copy' && ethotype show test", self.invoke("list"))
        path = Path("my copy").rename("renamed")
        self.assertEqual(self.overview()["fetched"], [])
        with chdir(path):
            self.invoke("list")
            self.invoke("list")
            self.assertEqual(self.overview()["fetched"],
                             [dict(path=str(Path.cwd()), name="test", cid=KEY)])
        (path / "property.cbor").unlink()
        self.assertEqual(self.overview()["fetched"], [])

    def test_cache_is_optional_and_invalid_records_are_ignored(self):
        raw = catalog.canonical({"rule": KEY})
        library.remember_catalog("test.eth", raw)
        root = library.directory()
        self.assertEqual(root.stat().st_mode & 0o077, 0)
        (root / "oops.org.json").write_text("not JSON")
        (root / "invalid.json").write_bytes(raw)
        (root / "link.eth.json").symlink_to(root / "test.eth.json")
        self.assertEqual(set(self.overview()["catalogs"]), {"winterlock.app", "test.eth"})
        with patch.dict(os.environ, ETHOTYPE_NO_CACHE="1"):
            library.remember_catalog("disabled.eth", raw)
            self.assertEqual(set(self.overview()["catalogs"]), {"winterlock.app"})
        self.assertNotIn("disabled.eth", self.overview()["catalogs"])
        with patch.object(library, "directory", side_effect=PermissionError()):
            library.remember_catalog("other.eth", raw)
            self.assertIn("winterlock.app", self.invoke("list"))
