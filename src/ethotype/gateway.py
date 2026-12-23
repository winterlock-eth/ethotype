"""Read bounded IPFS blocks over HTTPS. Only immutable blocks are cached, and every read checks the CID."""
from base64 import b32encode
from functools import lru_cache
from http.client import HTTPException, HTTPSConnection
import os
from queue import Empty, SimpleQueue
import re
from threading import Thread
from urllib.parse import urlsplit

from . import __version__, cache
from .content import DAG, PB, RAW, cid, valid
from .display import progress

OURS = "ipfs.winterlock.app"
DEFAULT = ("https://ipfs.winterlock.app,https://ipfs.filebase.io,"
           "https://gateway.pinata.cloud,https://trustless-gateway.link")
HEAD_START = 1.0  # Seconds before a slow gateway gets company.
HEADERS = {"Accept": "application/vnd.ipld.raw", "Accept-Encoding": "identity",
           "User-Agent": f"ethotype/{__version__}"}


def origins():
    values = os.environ.get("ETHOTYPE_GATEWAYS", DEFAULT).split(",")
    if len(values) > 4:
        raise ValueError("ETHOTYPE_GATEWAYS accepts up to four HTTPS origins")
    hosts = []
    for value in values:
        if not re.fullmatch(r"https://[A-Za-z0-9.-]+(?::[0-9]{1,5})?/?", value):
            raise ValueError("Use comma-separated HTTPS origins in ETHOTYPE_GATEWAYS, e.g. https://ipfs.winterlock.app")
        url = urlsplit(value)
        if not url.hostname or url.port == 0:
            raise ValueError("Invalid ETHOTYPE_GATEWAYS origin")
        hosts.append(url.netloc)
    return tuple(dict.fromkeys(hosts))


def _request(host, path, limit):
    # No redirects or decompression. Reject an oversized stream even without a length.
    conn = HTTPSConnection(host, timeout=15)
    try:
        conn.request("GET", path + "?format=raw", headers=HEADERS)
        with conn.getresponse() as response:
            if response.status != 200:
                raise ValueError(f"HTTP {response.status}")
            if response.length is not None and response.length > limit:
                raise ValueError("oversized block")
            data = response.read(limit + 1)
            if len(data) > limit:
                raise ValueError("oversized block")
            return data, response.getheader("X-Ipfs-Roots", "")
    finally:
        conn.close()


def _fetch(host, key, codec, limit):
    # A name supplies only an untrusted index hint. Never use a response
    # header to replace an expected CID, including for the proof itself.
    if codec is None:
        data, expected = _request(host, "/ipns/" + key, limit)
        kind = DAG if valid(expected, DAG) else PB
        if not valid(expected, kind):
            raise ValueError("missing index CID")
    else:
        data, _ = _request(host, "/ipfs/" + key, limit)
        expected, kind = key, codec
    if cid(data, kind) != expected:
        raise ValueError("CID mismatch")
    return data, kind


@lru_cache(maxsize=None)
def _over_limit():
    """Say it once per command. The other gateways still deliver the verdict."""
    progress(f"The request limit of {OURS} is reached. For regular use, see Ethotype Cloud at "
             "https://ethotype.winterlock.app")


def _read(hosts, key, codec, limit):
    """Ask gateways in order. A failed or slow one brings in the next. First verified answer wins."""
    results = SimpleQueue()

    def ask(host):
        try:
            results.put((host, _fetch(host, key, codec, limit), None))
        except Exception as err:  # The reader below must hear about every outcome.
            results.put((host, None, err))

    waiting, running, errors = list(hosts), 0, {}
    while waiting or running:
        if waiting:
            # A daemon thread lets the command exit while a slow gateway is still answering.
            Thread(target=ask, args=(waiting.pop(0),), daemon=True).start()
            running += 1
        try:
            host, found, err = results.get(timeout=HEAD_START if waiting else None)
        except Empty:
            continue
        running -= 1
        if err is None:
            return found
        if not isinstance(err, (HTTPException, OSError, ValueError)):
            raise err
        if host == OURS and str(err) == "HTTP 429":
            _over_limit()
        errors[host] = f"{host} ({str(err)[:100]})"
    raise ValueError(f"Could not retrieve {key}. " + ", ".join(errors[host] for host in hosts) +
                     ". Retry, configure ETHOTYPE_GATEWAYS, or set IPFS_PATH for Kubo.")


_cached = lru_cache(maxsize=16)(_read)


def read(key, codec, limit):
    hosts = origins()
    if codec is None or os.environ.get("ETHOTYPE_NO_CACHE") == "1":
        return _read(hosts, key, codec, limit)
    data = cache.load_block(key, limit)
    if data is not None and cid(data, codec) == key:
        return data, codec
    data, kind = _cached(hosts, key, codec, limit)
    cache.save_block(key, data)
    return data, kind


def _records(data, codec):
    """Only direct proof links in Ethotype's canonical map or a flat Kubo directory."""
    if codec == DAG:
        prefix = b"\x66format\x6cpcc-index-v1"
        # Every key is a 59-byte CID string. Every value is a tag-42 link.
        count = (len(data) - len(prefix) - 1) // 102 + 1
        if not 1 <= count <= 8193:
            raise ValueError("Invalid proof index size")
        head = (bytes([0xa0 + count]) if count < 24 else
                bytes([0xb8, count]) if count <= 255 else b"\xb9" + count.to_bytes(2, "big"))
        if not data.startswith(head + prefix) or len(data) != len(head + prefix) + (count - 1) * 102:
            raise ValueError("Invalid Ethotype proof index")
        for pos in range(len(head + prefix), len(data), 102):
            entry = data[pos:pos + 102]
            if entry[:2] != b"\x78\x3b" or entry[61:66] != b"\xd8\x2a\x58\x25\x00":
                raise ValueError("Invalid proof link")
            yield entry[2:61], entry[66:]
    else:
        # DAG-PB Links contain Hash, Name, and a varint Tsize. The final
        # Data field is UnixFS Directory. Sharded directories need Kubo.
        pos = 0
        while data[pos:pos+1] == b"\x12":
            size = data[pos+1:pos+2]
            if not size or not 101 <= size[0] <= 110:
                raise ValueError("Unsupported UnixFS link")
            end = pos + 2 + size[0]
            entry = data[pos+2:end]
            if not re.fullmatch(rb"\x0a\x24.{36}\x12\x3b.{59}\x18[\x80-\xff]*[\x00-\x7f]", entry, re.S):
                raise ValueError("Invalid UnixFS proof link")
            yield entry[40:99], entry[2:38]
            pos = end
        if data[pos:] != b"\x0a\x02\x08\x01":
            raise ValueError("Expected a flat UnixFS directory")


def lookup(source, codec, key, limit):
    data, kind = read(source, codec, limit)
    previous = b""
    result = None
    for name, binary in _records(data, kind):
        if name <= previous or not valid(name.decode("ascii")):
            raise ValueError("Invalid proof index key")
        previous = name
        proof = "b" + b32encode(binary).decode().lower().rstrip("=")
        if not valid(proof, RAW):
            raise ValueError("Expected a raw proof CID")
        if name == key.encode("ascii"):
            result = proof
    return result
