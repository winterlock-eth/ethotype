"""Validate one TXT record from the DNS root down, for systems without a working BIND delv.

Only a positive answer with an unbroken chain of signatures counts. Anything else, including an
algorithm or a layout this file does not know, is refused. The resolver is never trusted.
"""
from collections import namedtuple
from hashlib import sha256, sha384, sha512
import os
import re
import socket
import struct
import time

TXT, DS, RRSIG, DNSKEY = 16, 43, 46, 48
# SHA-256 of the root zone's keys, https://data.iana.org/root-anchors/root-anchors.xml
ROOT = ((20326, 8, 2, bytes.fromhex("e06d44b80b8f1d39a95c0b0d7c65d08458e880409bbc683457104237c7f8ec8d")),
        (38696, 8, 2, bytes.fromhex("683d2d0acb8c9b712a1948b27f741219298d0a450d612c483af444a4c0fb2b16")))
TIMEOUT = 12
CONNECT = 3  # Many routers never answer over TCP. Move on to the next resolver.
MAX_KEYS = 32
Signature = namedtuple("Signature", "covers algorithm labels ttl expires starts tag signer value head")
Curve = namedtuple("Curve", "p b n gx gy size hash")
CURVES = {
    13: Curve(2**256 - 2**224 + 2**192 + 2**96 - 1,
              0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b,
              0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551,
              0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
              0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5, 32, sha256),
    14: Curve(2**384 - 2**128 - 2**96 + 2**32 - 1,
              0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef,
              0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973,
              0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7,
              0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f,
              48, sha384),
}
# Algorithm: hash and the fixed ASN.1 prefix of its PKCS #1 v1.5 encoding.
RSA = {8: (sha256, bytes.fromhex("3031300d060960864801650304020105000420")),
       10: (sha512, bytes.fromhex("3051300d060960864801650304020305000440"))}


class Unverified(ValueError):
    pass


def _need(condition, reason):
    if not condition:
        raise Unverified(reason)


# Names are tuples of lowercase labels, the root is ().

def _labels(text):
    labels = tuple(label.encode("ascii").lower() for label in text.rstrip(".").split("."))
    _need(all(1 <= len(label) <= 63 for label in labels) and len(_wire(labels)) <= 255, "Invalid name")
    return labels


def _wire(labels):
    return b"".join(bytes([len(label)]) + label for label in labels) + b"\0"


def _name(data, pos, compressed=True):
    """Read a name. Pointers may only go backwards, and no honest name needs many."""
    labels, end, limit = [], None, pos
    for _ in range(256):
        _need(pos < len(data), "Truncated name")
        size = data[pos]
        if size >= 0xc0 and compressed:
            _need(pos + 1 < len(data), "Truncated name")
            target = (size & 0x3f) << 8 | data[pos + 1]
            _need(target < limit, "Invalid name pointer")
            end = pos + 2 if end is None else end
            pos = limit = target
            continue
        _need(size <= 63 and pos + 1 + size <= len(data), "Invalid name")
        pos += 1 + size
        if not size:
            labels = tuple(labels)
            _need(len(_wire(labels)) <= 255, "Name too long")
            return labels, pos if end is None else end
        labels.append(data[pos - size:pos].lower())
    raise Unverified("Too many steps in one name")


def _records(message, ident, name, kind):
    """Return the requested records and their signatures from one reply."""
    _need(len(message) >= 12, "Truncated reply")
    got, flags, questions, answers = struct.unpack(">4H", message[:8])
    _need(got == ident and flags & 0x8000 and not flags & 0x7a00 and questions == 1, "Unexpected reply")
    _need(flags & 15 in (0, 3), "The resolver reported an error")
    asked, pos = _name(message, 12)
    _need(asked == name and message[pos:pos + 4] == struct.pack(">2H", kind, 1), "Reply to another question")
    pos += 4
    records, signatures = set(), []
    for _ in range(answers):
        owner, pos = _name(message, pos)
        _need(pos + 10 <= len(message), "Truncated record")
        rtype, rclass, _, size = struct.unpack(">2HIH", message[pos:pos + 10])
        data = message[pos + 10:pos + 10 + size]
        pos += 10 + size
        _need(len(data) == size, "Truncated record")
        if owner != name or rclass != 1:
            continue
        if rtype == kind:
            records.add(data)
        elif rtype == RRSIG and size > 18 and data[:2] == struct.pack(">H", kind):
            signer, end = _name(data, 18, compressed=False)
            signatures.append(Signature(*struct.unpack(">HBBIIIH", data[:18]), signer, data[end:],
                                        data[:18] + _wire(signer)))
    return records, signatures


def _tag(key):
    total = sum(byte << 8 if i % 2 == 0 else byte for i, byte in enumerate(key))
    return (total + (total >> 16)) & 0xffff


def _rsa(algorithm, key, message, signature):
    digest, prefix = RSA[algorithm]
    size, start = (key[0], 1) if key[:1] != b"\0" else (int.from_bytes(key[1:3], "big"), 3)
    e, n = int.from_bytes(key[start:start + size], "big"), int.from_bytes(key[start + size:], "big")
    length = (n.bit_length() + 7) // 8
    value = int.from_bytes(signature, "big")
    if not 1024 <= n.bit_length() <= 4096 or not n & 1 or not 3 <= e < 2**64 or len(signature) != length or value >= n:
        return False
    # Compare the whole padded block. Never parse what the signature contains.
    tail = b"\0" + prefix + digest(message).digest()
    return pow(value, e, n).to_bytes(length, "big") == b"\0\1" + b"\xff" * (length - 2 - len(tail)) + tail


def _add(c, a, b):
    """Add two affine points. None is the point at infinity."""
    if a is None or b is None:
        return b if a is None else a
    (x1, y1), (x2, y2) = a, b
    if x1 == x2 and (y1 + y2) % c.p == 0:
        return None
    slope = ((3 * x1 * x1 - 3) * pow(2 * y1, -1, c.p) if a == b else (y2 - y1) * pow(x2 - x1, -1, c.p)) % c.p
    x = (slope * slope - x1 - x2) % c.p
    return x, (slope * (x1 - x) - y1) % c.p


def _multiply(c, k, point):
    result = None
    while k:
        if k & 1:
            result = _add(c, result, point)
        point = _add(c, point, point)
        k >>= 1
    return result


def _ecdsa(algorithm, key, message, signature):
    c = CURVES[algorithm]
    if len(key) != 2 * c.size or len(signature) != 2 * c.size:
        return False
    x, y, r, s = (int.from_bytes(half, "big") for data in (key, signature) for half in (data[:c.size], data[c.size:]))
    if x >= c.p or y >= c.p or (y * y - (x * x * x - 3 * x + c.b)) % c.p or not 0 < r < c.n or not 0 < s < c.n:
        return False
    w = pow(s, -1, c.n)
    z = int.from_bytes(c.hash(message).digest(), "big")
    point = _add(c, _multiply(c, z * w % c.n, (c.gx, c.gy)), _multiply(c, r * w % c.n, (x, y)))
    return point is not None and point[0] % c.n == r


def _signed(name, kind, records, signatures, zone, keys, now):
    """Does a key of this zone sign exactly these records?"""
    attempts = 0
    for sig in signatures:
        # A label count below the name's would be a wildcard, which needs a second proof. Refuse it.
        if (sig.signer != zone or sig.covers != kind or sig.labels != len(name)
                or not sig.starts <= now <= sig.expires):
            continue
        owner = _wire(name) + struct.pack(">2HI", kind, 1, sig.ttl)
        message = sig.head + b"".join(owner + struct.pack(">H", len(data)) + data for data in sorted(records))
        for key in keys:
            flags, protocol, algorithm = struct.unpack(">HBB", key[:4])
            # Zone key, not revoked.
            if not flags & 0x100 or flags & 0x80 or protocol != 3 or algorithm != sig.algorithm or _tag(key) != sig.tag:
                continue
            attempts += 1
            _need(attempts <= 8, "Too many signatures")
            verify = _rsa if algorithm in RSA else _ecdsa if algorithm in CURVES else None
            if verify and verify(algorithm, key[4:], message, sig.value):
                return True
    return False


def _above(name, signatures, strict):
    _need(signatures, "Missing signature")
    zone = signatures[0].signer
    _need(len(zone) <= len(name) - strict and name[len(name) - len(zone):] == zone, "Signed by an unrelated zone")
    return zone


def _keys(zone, ask, now):
    """Return the zone's keys after checking every delegation from the root."""
    if zone:
        records, signatures = ask(zone, DS)
        parent = _above(zone, signatures, strict=True)
        _need(len(records) <= MAX_KEYS, "Too many delegation records")
        _need(records and _signed(zone, DS, records, signatures, parent, _keys(parent, ask, now), now),
              "Broken delegation")
        trusted = [(*struct.unpack(">HBB", data[:4]), data[4:]) for data in records if len(data) > 4]
    else:
        trusted = ROOT
    keys, signatures = ask(zone, DNSKEY)
    keys = [key for key in keys if len(key) > 4]
    _need(len(keys) <= MAX_KEYS, "Too many keys")
    digests = {2: sha256, 4: sha384}
    entry = [key for key in keys for tag, algorithm, kind, digest in trusted
             if kind in digests and key[3] == algorithm and _tag(key) == tag
             and digests[kind](_wire(zone) + key).digest() == digest]
    _need(entry and _signed(zone, DNSKEY, keys, signatures, zone, entry, now), "Unverified zone keys")
    return keys


def _asker(server, deadline):
    def ask(name, kind):
        ident = int.from_bytes(os.urandom(2), "big")
        # Recursion desired, plus an EDNS record that requests signatures.
        query = (struct.pack(">6H", ident, 0x0100, 1, 0, 0, 1) + _wire(name) + struct.pack(">2H", kind, 1)
                 + b"\0" + struct.pack(">2HIH", 41, 1232, 0x8000, 0))

        def left():
            seconds = deadline - time.monotonic()
            _need(seconds > 0, "Timed out")
            return seconds

        with socket.create_connection((server, 53), timeout=min(left(), CONNECT)) as conn:
            conn.sendall(struct.pack(">H", len(query)) + query)
            data = b""
            while len(data) < 2 or len(data) < 2 + int.from_bytes(data[:2], "big"):
                conn.settimeout(left())
                chunk = conn.recv(65537)
                _need(chunk, "Truncated reply")
                data += chunk
        return _records(data[2:2 + int.from_bytes(data[:2], "big")], ident, name, kind)
    return ask


def _text(name, data):
    """One record in delv's notation, so that both paths share the same strict reader."""
    parts, pos = [], 0
    while pos < len(data):
        size = data[pos]
        _need(pos + 1 + size <= len(data), "Invalid TXT record")
        parts.append("".join(chr(b) if 32 <= b < 127 and b not in b'"\\' else f"\\{b:03d}"
                             for b in data[pos + 1:pos + 1 + size]))
        pos += 1 + size
    return f"{name} TXT " + " ".join(f'"{part}"' for part in parts)


def system_resolver():
    try:
        with open("/etc/resolv.conf", encoding="utf-8", errors="replace") as stream:
            found = re.search(r"^[ \t]*nameserver[ \t]+(\S+)", stream.read(1 << 16), re.M)
        return found and found[1]
    except OSError:
        return None


def lookup(query, server, *, ask=None, now=None):
    """Return a status line and the records, or None if the answer cannot be verified."""
    try:
        name = _labels(query)
        ask = ask or _asker(server, time.monotonic() + TIMEOUT)
        now = int(time.time()) if now is None else now
        records, signatures = ask(name, TXT)
        if not records:
            return ["; no record"]
        lines = [_text(query, data) for data in sorted(records)]
        if not signatures:
            return ["; unsigned answer", *lines]
        zone = _above(name, signatures, strict=False)
        if _signed(name, TXT, records, signatures, zone, _keys(zone, ask, now), now):
            return ["; fully validated", *lines]
    except (OSError, ValueError, struct.error, IndexError):
        pass
    return None
