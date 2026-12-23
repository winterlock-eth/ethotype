"""Discovery budgets and catalog sizes. No real network calls."""
from contextlib import redirect_stderr
from io import StringIO
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from ethotype import catalog, cli, ipfs

CID = ipfs.cid(b"rule", ipfs.DAG)
DIGEST = "00" * 32


@patch.dict(os.environ, IPFS_PATH="/unused-kubo-test-repo")
class IndexDiscovery(unittest.TestCase):
    def test_explicit_snapshots_are_lazy_and_deduplicated(self):
        proof = ipfs.cid(b"proof")
        other = ipfs.cid(b"second", ipfs.DAG)
        with patch.dict(os.environ, ETHOTYPE_INDEXES=f"{CID},{CID},{other}"), \
                patch.object(ipfs, "_text", return_value="/ipfs/" + proof) as run:
            results = ipfs.discover(CID, DIGEST)
            self.assertEqual(next(results), proof)
            self.assertEqual(run.call_count, 1)
            self.assertEqual(list(results), [])
            self.assertEqual(run.call_count, 2)
            for call in run.call_args_list:
                self.assertEqual(call.args[0], "resolve")

    def test_ipns_is_one_hop_and_unusable_hints_do_not_mask_good_ones(self):
        name = "k51" + "a" * 59
        proof = ipfs.cid(b"proof")
        for bad in ("/ipns/" + name, "/ipfs/" + CID + "/sub", "/ipfs/" + proof,
                    "/ipfs/" + CID + "?x", ipfs.IpfsError("timeout")):
            with patch.dict(os.environ, ETHOTYPE_INDEXES=f"{name},{CID}"), \
                    patch.object(ipfs, "_text", side_effect=[bad, "/ipfs/" + proof]) as run:
                self.assertEqual(list(ipfs.discover(CID, DIGEST)), [proof])
                self.assertIn("--recursive=false", run.call_args_list[0].args)
                self.assertEqual(run.call_count, 2)

    def test_any_unixfs_directory_can_be_a_snapshot(self):
        root = ipfs.cid(b"directory", ipfs.PB)
        with patch.dict(os.environ, ETHOTYPE_INDEXES=root):
            self.assertEqual(ipfs.indexes(), (root,))

    def test_own_choice_then_catalog_in_use_then_known_catalogs(self):
        own, named, known = (ipfs.cid(name, ipfs.DAG) for name in (b"own", b"named", b"known"))
        with patch.dict(os.environ):
            os.environ.pop("ETHOTYPE_INDEXES", None)
            self.assertEqual(ipfs.indexes((named,), (known, named)), (named, known))
            self.assertEqual(ipfs.indexes(), ())
            os.environ["ETHOTYPE_INDEXES"] = own
            self.assertEqual(ipfs.indexes((named, own), (known,)), (own, named))

    def test_invalid_sources_before_network(self):
        for value in ("", "self", "/ipns/x", CID + "/foo", "example.org", ipfs.cid(b"proof"),
                      ",".join([CID] * 33)):
            with patch.dict(os.environ, ETHOTYPE_INDEXES=value), patch.object(ipfs, "_text") as run:
                with self.assertRaisesRegex(ipfs.IpfsError, "ETHOTYPE_INDEXES"):
                    list(ipfs.discover(CID, DIGEST))
                run.assert_not_called()

    def test_unexpected_index_data_cannot_be_republished(self):
        name = "k51" + "a" * 59
        for data in (b"{}", b'{"format":"pcc-index-v1","unexpected":true}', b'[]'):
            with patch.object(ipfs, "_text", return_value="/ipfs/" + CID), \
                    patch.object(ipfs, "_run", return_value=data), self.assertRaisesRegex(ipfs.IpfsError, "unrelated"):
                ipfs._entries(name)


@patch.dict(os.environ, IPFS_PATH="/unused-kubo-test-repo")
class CatalogBudget(unittest.TestCase):
    def setUp(self):
        # 255 long labels and one slightly shorter one fill the JSON budget.
        self.full = {f"x{i:062d}": CID for i in range(255)}
        self.full["y" * 62] = CID
        self.over = dict(self.full)
        self.over["y" * 63] = self.over.pop("y" * 62)
        self.assertEqual(len(catalog.canonical(self.full)), catalog.LIMIT)
        self.assertEqual(len(catalog.canonical(self.over)), catalog.LIMIT + 1)

    def test_author_pin_and_fetch_same_budget(self):
        for entries in (self.full, {f"x{i}": CID for i in range(400)}):
            project = "[properties]\n" + "".join(f'{label} = "Rule.lean"\n' for label in entries)
            self.assertEqual(catalog.table(project).keys(), entries.keys())
            raw = catalog.canonical(entries)
            with patch.object(ipfs, "_run", return_value=raw), redirect_stderr(StringIO()):
                self.assertEqual(catalog.load(ipfs.cid(raw), None).entries, entries)

        project = "[properties]\n" + "".join(f'{label} = "Rule.lean"\n' for label in self.over)
        with self.assertRaisesRegex(ValueError, "32 KiB"):
            catalog.table(project)
        with patch.object(cli, "publish_rules") as publish, patch.object(ipfs, "put") as put:
            with self.assertRaisesRegex(ValueError, "32 KiB"):
                cli.publish_catalog(catalog.Catalog(self.over), {CID: b"rule"}, None)
            publish.assert_not_called()
            put.assert_not_called()
        raw = catalog.canonical(self.over)
        with patch.object(ipfs, "_run", return_value=raw), self.assertRaises(ipfs.IpfsError):
            catalog.load(ipfs.cid(raw), None)

    def test_tracked_toml_can_be_larger_than_public_json(self):
        text = "[properties]\n" + "".join(
            f'{label} = {{ cid = "{CID}", source = "example.org" }}\n' for label in self.full)
        self.assertGreater(len(text), catalog.LIMIT)
        with tempfile.TemporaryDirectory() as work, patch.object(catalog, "FILE", Path(work) / "ethotype.toml"):
            path = catalog.FILE
            path.write_text(text)
            self.assertEqual(catalog.local(path), (self.full, dict.fromkeys(self.full, "example.org")))
            with self.assertRaisesRegex(ValueError, "32 KiB"):
                catalog.edit("example.org", "extra", CID)
            self.assertEqual(path.read_text(), text)
            entry = f'\n[properties]\nx = "{CID}"\n'
            full = "#" * (catalog.LOCAL_LIMIT - len(entry)) + entry
            path.write_text(full)
            with self.assertRaisesRegex(ValueError, "256 KiB"):
                catalog.edit("example.org", "extra", CID)
            self.assertEqual(path.read_text(), full)
            path.write_text(full + "\n")
            with self.assertRaisesRegex(ValueError, "256 KiB"):
                catalog.local(path)
