"""Offline checks with no resolver, publisher or network available."""
from dataclasses import replace
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import zlib

from ethotype import composition, identity, verifier
from integration.install_wallet import install_verifier


CODE = b"\0\1"
CHILD = b"\0\2"
RULE = b"predicate-v1 code:1 storage:0 wallet:owner\n"
LEAF = b"predicate-v1\n"
PROP = identity.property_id(RULE)
CODES = (CODE, CHILD)
ROWS = ((42, 42), (77, 42))
FACT = verifier.Claim((1,), LEAF, zlib.compress(composition._header(CHILD, "PASS") + b"\n"))
LINK = verifier.Claim((0, 1), RULE, zlib.compress(
    composition._header(CODE, "LINK") + f" 0 1:{identity.property_id(LEAF)}\n".encode()))
CLAIMS = (FACT, LINK)


class OfflineReplay(unittest.TestCase):
    def test_isolated_installation(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = install_verifier(Path(tmp) / "checker")
            for name in ("ethotype/cli.py", "ethotype/__main__.py", "ethotype/resolver.py", "ethotype/ipfs.py",
                         "ethotype/ethereum.py", "ethotype/lean/export", "ethotype/lean/Prove.lean", "ethotype/lean/PccPack.lean"):
                self.assertFalse((directory / name).exists())
            subprocess.run([sys.executable, "-ISB", "-c", """
import os, sys
sys.path.insert(0, os.getcwd())
from ethotype import verifier
verifier.identity.check_installation()
assert 'ethotype.cli' not in sys.modules and 'socket' not in sys.modules
"""], cwd=directory, check=True)

    def test_reconstruct_graph_and_preserve_rows(self):
        def replay(args, **kwargs):
            work = args[-1]
            self.assertEqual(args[1], "link-check")
            self.assertEqual((work / "graph").read_text(), "1 -\n0,1 0\n")
            self.assertEqual((work / "values").read_text(), "42 42\n77 42\n")
            self.assertEqual((work / "c1.hex").read_text(), "0002")
            self.assertEqual((work / "c1.digest").read_text(), sha256(CHILD).hexdigest())
            return subprocess.CompletedProcess(args, 0, b"PASS\nFAIL\n")
        with patch.object(subprocess, "run", side_effect=replay):
            self.assertEqual(verifier.verify(PROP, CODES, ROWS, CLAIMS), (0, 1))

    def test_reject_substitution_before_lean(self):
        for claims in ((), (LINK,), (FACT, FACT, LINK), (LINK, FACT),
                       (replace(FACT, rule=LEAF + b"c False\n"), LINK),
                       (replace(FACT, positions=(0,)), LINK),
                       (replace(FACT, positions=(-1,)), LINK),
                       (replace(FACT, proof=b"bad"), LINK),
                       (FACT, replace(LINK, rule=RULE.replace(b"storage:0", b"storage:3"))),
                       (FACT, replace(LINK, positions=(1, 0))),
                       (FACT,) * composition.MAX_NODES + (LINK,)):
            with self.subTest(claims=claims), patch.object(subprocess, "run") as run:
                self.assertEqual(verifier.verify(PROP, CODES, ROWS, claims), (2, 2))
                run.assert_not_called()

    def test_reject_undeclared_relative_paths_even_for_identical_code(self):
        parent = b"predicate-v1 code:1 code:2 code:1/2\n"
        child = b"predicate-v1 code:2\n"
        def claim(positions, rule, refs):
            raw = composition._header(CODE, "LINK") + f" - {refs}\n".encode()
            return verifier.Claim(positions, rule, zlib.compress(raw))
        # The intermediate subject's slot 2 must map to position 3. Position 2
        # refers to the original target's slot 2 and is not interchangeable.
        root = claim((0, 1, 2, 3), parent, f"1,2:{identity.property_id(child)}")
        mid = claim((1, 2), child, f"1:{identity.property_id(LEAF)}")
        leaf = verifier.Claim((2,), LEAF, zlib.compress(composition._header(CODE, "PASS") + b"\n"))
        with patch.object(subprocess, "run") as run:
            self.assertEqual(verifier.verify(identity.property_id(parent), (CODE,) * 4, ((),),
                                             (leaf, mid, root)), (2,))
            run.assert_not_called()

    def test_reject_bad_observations_and_unexpected_property(self):
        with patch.object(subprocess, "run") as run:
            for codes in ((), (CODE,), (CODE, b""), CODES[::-1], CODES + (CODE,)):
                self.assertEqual(verifier.verify(PROP, codes, ROWS, CLAIMS), (2, 2))
            for row in ((), (0,), (True, 1), (-1, 2), (0, 2**256), ("1", 2)):
                self.assertEqual(verifier.verify(PROP, CODES, (row,), CLAIMS), (2,))
            self.assertEqual(verifier.verify(identity.property_id(LEAF), CODES, ROWS, CLAIMS), (2, 2))
            run.assert_not_called()

    def test_no_partial_or_unexpected_results(self):
        for rc, out in [(0, b"PASS\n"), (1, b"PASS\nFAIL\n"), (0, b"PASS\nUNKNOWN\n"),
                        (0, b"PASS\nFAIL\nPASS\n")]:
            with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], rc, out)):
                self.assertEqual(verifier.verify(PROP, CODES, ROWS, CLAIMS), (2, 2))
        with patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired("ethotype", 120)):
            self.assertEqual(verifier.verify(PROP, CODES, ROWS, CLAIMS), (2, 2))
