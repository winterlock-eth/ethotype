"""Validate a recorded chain from the DNS root, then try to forge one with invented keys."""
from base64 import b64decode
from contextlib import redirect_stderr
from hashlib import sha256, sha512
from io import StringIO
import json
import os
from pathlib import Path
import random
import struct
import time
import tempfile
import unittest
from unittest.mock import patch

from ethotype import dnssec, domains, ipfs

RECORDED = json.loads((Path(__file__).parent / "data/dnssec-winterlock.json").read_text())
QUERY = "_dnslink.pcc.winterlock.app."
NOW = 1_800_000_000
# Throwaway RSA test keys: modulus as p * q, public exponent 65537.
PRIMES = [int(x, 16) for x in json.loads((Path(__file__).parent / "data/rsa-test-primes.json").read_text())]


def recorded(replies, now=RECORDED["now"]):
    def ask(name, kind):
        return dnssec._records(replies[f"{b'.'.join(name).decode()}. {kind}"], 0, name, kind)
    return dnssec.lookup(QUERY, None, ask=ask, now=now)


class Key:
    """An RSA signer that shares no code with the validator."""
    def __init__(self, i, flags=257, algorithm=8):
        p, q = PRIMES[2 * i], PRIMES[2 * i + 1]
        self.n, self.d, self.algorithm = p * q, pow(65537, -1, (p - 1) * (q - 1)), algorithm
        self.record = struct.pack(">HBB", flags, 3, algorithm) + b"\3\1\0\1" + self.n.to_bytes(256, "big")
        self.tag = dnssec._tag(self.record)

    def ds(self, zone):
        return struct.pack(">HBB", self.tag, self.algorithm, 2) + sha256(wire(zone) + self.record).digest()

    def sign(self, name, kind, records, zone, *, labels=None, starts=NOW - 10, ends=NOW + 10, algorithm=None):
        head = struct.pack(">HBBIIIH", kind, algorithm or self.algorithm, len(name) if labels is None else labels,
                           300, ends, starts, self.tag) + wire(zone)
        body = b"".join(wire(name) + struct.pack(">2HIH", kind, 1, 300, len(r)) + r for r in sorted(records))
        digest, prefix = {8: (sha256, "3031300d060960864801650304020105000420"),
                          10: (sha512, "3051300d060960864801650304020305000440")}[self.algorithm]
        tail = b"\0" + bytes.fromhex(prefix) + digest(head + body).digest()
        block = b"\0\1" + b"\xff" * (254 - len(tail)) + tail
        return head + pow(int.from_bytes(block, "big"), self.d, self.n).to_bytes(256, "big")


def wire(name):
    return b"".join(bytes([len(x)]) + x for x in name) + b"\0"


def reply(name, kind, records, signatures, extra=()):
    rows = [(name, kind, r) for r in records] + [(name, 46, s) for s in signatures] + list(extra)
    return (struct.pack(">6H", 0, 0x8180, 1, len(rows), 0, 0) + wire(name) + struct.pack(">2H", kind, 1)
            + b"".join(wire(n) + struct.pack(">2HIH", k, 1, 300, len(d)) + d for n, k, d in rows))


class World:
    """root -> org -> example.org, and the unrelated evil.org under the same parent."""
    ORG, ZONE, EVIL = (b"org",), (b"example", b"org"), (b"evil", b"org")
    NAME = (b"_dnslink", b"pcc", b"example", b"org")

    def __init__(self, algorithm=8):
        self.root, self.org, self.zone, self.evil = (Key(i, algorithm=algorithm) for i in range(4))
        self.replies = {}
        for name, key in (((), self.root), (self.ORG, self.org), (self.ZONE, self.zone), (self.EVIL, self.evil)):
            self.put(name, dnssec.DNSKEY, [key.record], key, name)
        for name, key, parent, signer in ((self.ORG, self.org, (), self.root), (self.ZONE, self.zone, self.ORG, self.org),
                                          (self.EVIL, self.evil, self.ORG, self.org)):
            self.put(name, dnssec.DS, [key.ds(name)], signer, parent)
        self.put(self.NAME, dnssec.TXT, [b"\4good"], self.zone, self.ZONE)

    def put(self, name, kind, records, key, zone, **kw):
        self.replies[name, kind] = reply(name, kind, records, [key.sign(name, kind, records, zone, **kw)])

    def lookup(self, now=NOW):
        def ask(name, kind):
            return dnssec._records(self.replies[name, kind], 0, name, kind)
        root = self.root.record
        anchors = ((dnssec._tag(root), root[3], 2, sha256(b"\0" + root).digest()),)
        with patch.object(dnssec, "ROOT", anchors):
            return dnssec.lookup("_dnslink.pcc.example.org.", None, ask=ask, now=now)


class Validation(unittest.TestCase):
    def test_recorded_answer_from_the_real_root(self):
        replies = {key: b64decode(value) for key, value in RECORDED["replies"].items()}
        self.assertEqual(recorded(replies), ["; fully validated", RECORDED["answer"]])
        for when in (0, RECORDED["now"] + 365 * 86400, 2**32 + RECORDED["now"]):
            self.assertIsNone(recorded(replies, when))
        # No change to any reply may alter what counts as validated.
        rng = random.Random(1)
        for _ in range(400):
            key = rng.choice(list(replies))
            data = bytearray(replies[key])
            for _ in range(rng.choice((1, 1, 2, 5))):
                data[rng.randrange(len(data))] = rng.randrange(256)
            data = data[:rng.randrange(len(data))] if rng.random() < .2 else data
            answer = recorded(replies | {key: bytes(data)})
            if answer and answer[0] == "; fully validated":
                self.assertEqual(answer[1:], [RECORDED["answer"]])

    def test_invented_hierarchy_accepts_only_its_own_signatures(self):
        for algorithm in (8, 10):
            self.assertEqual(World(algorithm).lookup(), ["; fully validated", '_dnslink.pcc.example.org. TXT "good"'])
        name, zone, evil, org = World.NAME, World.ZONE, World.EVIL, World.ORG
        bad = [b"\3bad"]

        def attack(change):
            world = World()
            change(world)
            self.assertIsNone(world.lookup())

        def replace_records(w):
            good = w.zone.sign(name, dnssec.TXT, [b"\4good"], zone)
            w.replies[name, dnssec.TXT] = reply(name, dnssec.TXT, bad, [good])

        def add_record(w):
            good = w.zone.sign(name, dnssec.TXT, [b"\4good"], zone)
            w.replies[name, dnssec.TXT] = reply(name, dnssec.TXT, [b"\4good", *bad], [good])

        def own_keys(w):
            w.put(zone, dnssec.DNSKEY, [w.evil.record], w.evil, zone)
            w.put(name, dnssec.TXT, bad, w.evil, zone)

        def smuggled_key(w):
            # The attacker's key sits next to the real one, but the real one did not sign that set.
            w.put(zone, dnssec.DNSKEY, [w.zone.record, w.evil.record], w.evil, zone)
            w.put(name, dnssec.TXT, bad, w.evil, zone)

        def own_delegation(w):
            own_keys(w)
            w.put(zone, dnssec.DS, [w.evil.ds(zone)], w.evil, evil)

        def self_signed_delegation(w):
            own_keys(w)
            w.put(zone, dnssec.DS, [w.evil.ds(zone)], w.evil, zone)

        def key_record_as_text(w):
            sig = w.zone.sign(zone, dnssec.DNSKEY, [w.zone.record], zone)
            w.replies[name, dnssec.TXT] = reply(name, dnssec.TXT, [w.zone.record], [sig])

        def not_a_zone_key(w):
            key = Key(2, flags=1)
            w.put(zone, dnssec.DS, [key.ds(zone)], w.org, org)
            w.put(zone, dnssec.DNSKEY, [key.record], key, zone)
            w.put(name, dnssec.TXT, bad, key, zone)

        for change in (replace_records, add_record, own_keys, smuggled_key, own_delegation, self_signed_delegation,
                       key_record_as_text, not_a_zone_key,
                       lambda w: w.put(name, dnssec.TXT, bad, w.evil, evil),
                       lambda w: w.put(name, dnssec.TXT, bad, w.evil, zone),
                       lambda w: w.put(name, dnssec.TXT, bad, w.zone, zone, labels=3),
                       lambda w: w.put(name, dnssec.TXT, bad, w.zone, zone, starts=NOW + 1),
                       lambda w: w.put(name, dnssec.TXT, bad, w.zone, zone, ends=NOW - 1),
                       lambda w: w.put(name, dnssec.TXT, bad, w.zone, zone, algorithm=5),
                       lambda w: w.put(zone, dnssec.DS, [w.zone.ds(evil)], w.org, org)):
            with self.subTest(change=getattr(change, "__name__", "")):
                attack(change)

    def test_only_the_asked_name_counts(self):
        world = World()
        other = (b"other", b"example", b"org")
        world.replies[World.NAME, dnssec.TXT] = reply(World.NAME, dnssec.TXT, [], [], [(other, dnssec.TXT, b"\3bad")])
        self.assertEqual(world.lookup(), ["; no record"])
        world.replies[World.NAME, dnssec.TXT] = reply(World.NAME, dnssec.TXT, [b"\3bad"], [])
        self.assertEqual(world.lookup(), ["; unsigned answer", '_dnslink.pcc.example.org. TXT "bad"'])

    def test_hostile_replies_end_quickly(self):
        # A ladder of pointers, entered from the top by every record.
        name = World.NAME
        head = struct.pack(">6H", 0, 0x8180, 1, 4000, 0, 0) + wire(name) + struct.pack(">2H", dnssec.TXT, 1)
        ladder = bytearray(head + b"\0" + struct.pack(">2HIH", 99, 1, 0, 0))
        start = len(ladder) + 11
        steps = b"\0\0" + b"".join(struct.pack(">H", 0xc000 | start + 2 * i) for i in range(6000))
        ladder += b"\0" + struct.pack(">2HIH", 99, 1, 0, len(steps)) + steps
        ladder += (struct.pack(">H", 0xc000 | start + 12000) + struct.pack(">2HIH", 99, 1, 0, 0)) * 3900
        began = time.process_time()
        with self.assertRaises(dnssec.Unverified):
            dnssec._records(bytes(ladder), 0, name, dnssec.TXT)
        world = World()
        many = [world.zone.record] + [struct.pack(">HBB", 257, 3, 8) + bytes([i, 1]) * 9 for i in range(200)]
        world.put(World.ZONE, dnssec.DNSKEY, many, world.zone, World.ZONE)
        self.assertIsNone(world.lookup())
        self.assertLess(time.process_time() - began, 2)

    def test_curves_match_openssl(self):
        # Keys and signatures made with OpenSSL.
        for number, curve in dnssec.CURVES.items():
            g = curve.gx, curve.gy
            self.assertEqual((g[1] ** 2 - (g[0] ** 3 - 3 * g[0] + curve.b)) % curve.p, 0)
            self.assertIsNone(dnssec._multiply(curve, curve.n, g))
            vector = VECTORS[number]
            key, message, signature = (b64decode(vector[x]) for x in ("key", "message", "signature"))
            self.assertTrue(dnssec._ecdsa(number, key, message, signature))
            zero, order = bytes(curve.size), curve.n.to_bytes(curve.size, "big")
            r, s = signature[:curve.size], signature[curve.size:]
            for bad in (zero + s, r + zero, order + s, r + order, s + r, signature[:-1], b""):
                self.assertFalse(dnssec._ecdsa(number, key, message, bad))
            self.assertFalse(dnssec._ecdsa(number, key, message + b"x", signature))
            self.assertFalse(dnssec._ecdsa(number, zero * 2, message, signature))

    def test_text_uses_the_same_strict_notation_as_delv(self):
        self.assertEqual(dnssec._text("x.", b"\2ab\1c"), 'x. TXT "ab" "c"')
        self.assertEqual(dnssec._text("x.", b"\5a\"\\\n\xff"), 'x. TXT "a\\034\\092\\010\\255"')


class Fallback(unittest.TestCase):
    """The rules about which resolver may see a name also hold without delv."""
    KEY = ipfs.cid(b"{}")

    def ask(self, replies, browse=False, **env):
        servers = []

        def lookup(query, server):
            servers.append(server)
            return replies[len(servers) - 1]
        clean = {k: v for k, v in os.environ.items()
                 if k not in ("ETHOTYPE_DNS_SERVER", "IPFS_PATH", "LIBP2P_FORCE_PNET")}
        with patch.dict(os.environ, clean | env, clear=True), redirect_stderr(StringIO()), \
                patch.object(domains.shutil, "which", return_value=None), \
                patch.object(dnssec, "system_resolver", return_value="192.0.2.53"), \
                patch.object(dnssec, "lookup", side_effect=lookup):
            try:
                return domains.resolve("example.org", None, browse=browse), servers
            except ValueError as err:
                return str(err), servers

    def test_a_delv_that_cannot_verify_does_not_end_the_lookup(self):
        # What /usr/bin/delv does on every Mac.
        text = f'_dnslink.pcc.example.org. TXT "dnslink=/ipfs/{self.KEY}"'
        with tempfile.TemporaryDirectory() as folder:
            delv = Path(folder) / "delv"
            delv.write_text("#!/bin/sh\necho ';; none:29: no crypto support'\n"
                            "echo 'delv: No trusted keys were loaded' >&2\nexit 1\n")
            delv.chmod(0o755)
            with patch.dict(os.environ, PATH=f"{folder}{os.pathsep}{os.defpath}", ETHOTYPE_DNS_SERVER="192.0.2.1"), \
                    patch.object(dnssec, "lookup", return_value=["; fully validated", text]) as lookup:
                self.assertEqual(domains.resolve("example.org", None), self.KEY)
                lookup.assert_called_once_with("_dnslink.pcc.example.org.", "192.0.2.1")
                lookup.return_value = ["; unsigned answer", text]
                with self.assertRaisesRegex(ValueError, "may be forged"):
                    domains.resolve("example.org", None, browse=True)

    def test_servers_and_verdicts(self):
        text = f'_dnslink.pcc.example.org. TXT "dnslink=/ipfs/{self.KEY}"'
        good, unsigned, missing = (["; fully validated", text], ["; unsigned answer", text], ["; no record"])
        self.assertEqual(self.ask([good]), (self.KEY, ["192.0.2.53"]))
        both = ["192.0.2.53", domains.PUBLIC_DNS]
        for first in (None, unsigned, missing):
            self.assertEqual(self.ask([first, good]), (self.KEY, both))
        # Without delv nothing proves that a domain is unsigned, so browsing refuses it as well.
        for browse in (False, True):
            for second, reason in ((None, "No validated"), (unsigned, "may be forged"), (missing, "No catalog")):
                found, servers = self.ask([None, second], browse=browse)
                self.assertIn(reason, found)
                self.assertEqual(servers, both)
            self.assertIn("may be forged", self.ask([unsigned], browse=browse, ETHOTYPE_DNS_SERVER="192.0.2.1")[0])
        for env, server in (({"ETHOTYPE_DNS_SERVER": "192.0.2.1"}, "192.0.2.1"), ({"IPFS_PATH": "/x"}, "192.0.2.53")):
            found, servers = self.ask([None], **env)
            self.assertIn("No validated", found)
            self.assertEqual(servers, [server])


VECTORS = {int(k): v for k, v in json.loads((Path(__file__).parent / "data/ecdsa-vectors.json").read_text()).items()}

if __name__ == "__main__":
    unittest.main()
