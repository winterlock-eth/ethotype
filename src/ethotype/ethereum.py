"""Resolve one contract and share its pinned observations across a wallet check."""
from dataclasses import dataclass, field
from functools import lru_cache
from http.client import HTTPException
import json
import os
from pathlib import Path
import re
from urllib.parse import urlsplit
from urllib.request import Request, urlopen

from ethotype.lean.runtime import MAX_RUNTIME, read_runtime
from . import __version__

# Ethereum mainnet, four independent operators without registration. ETH_RPC_URL replaces them.
PUBLIC = ("https://ethereum-rpc.publicnode.com", "https://mainnet.gateway.tenderly.co",
          "https://ethereum.public.blockpi.network/v1/rpc/public", "https://eth-mainnet.public.blastapi.io")
_ADDRESS = re.compile(r"0x[0-9a-fA-F]{40}")
_WORD = re.compile(r"0x[0-9a-fA-F]{64}")
_QUANTITY = re.compile(r"0x(?:0|[1-9a-fA-F][0-9a-fA-F]{0,63})")


def runtime(text):
    if not 4 <= len(text) <= 2 * MAX_RUNTIME + 2 or not re.fullmatch(r"0x(?:[a-fA-F0-9]{2})+", text):
        raise ValueError(f"Expected 1–{MAX_RUNTIME} bytes of runtime code")
    return bytes.fromhex(text[2:])


@lru_cache(maxsize=None)
def public():
    """The first service that answers. One command reads everything there, so that all of it is one chain."""
    for url in PUBLIC:
        try:
            if rpc("eth_chainId", [], url) == "0x1":
                return url
        except (OSError, HTTPException, ValueError):
            continue
    raise ValueError("No public Ethereum service answered. Try again or set ETH_RPC_URL to your own RPC endpoint")


def service():
    """Name the preset service that was used. A configured address can hold a key, so never print that."""
    if os.environ.get("ETH_RPC_URL") or not public.cache_info().currsize:
        return None
    return urlsplit(public()).hostname


def rpc(method, params, url=None):
    url = url or os.environ.get("ETH_RPC_URL") or PUBLIC
    if url is PUBLIC:
        url = public()
    if not url.startswith(("http://", "https://")):
        raise ValueError("ETH_RPC_URL and ENS_RPC_URL must start with https:// or http://")
    # Many services refuse Python's default program name.
    req = Request(url, json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode(),
                  {"Content-Type": "application/json", "User-Agent": f"ethotype/{__version__}"})
    limit = {"eth_getCode": 4096 + 2 * MAX_RUNTIME, "eth_getBlockByNumber": 1 << 20}.get(method, 4096)
    with urlopen(req, timeout=10) as response:
        raw = response.read(limit + 1)
    if len(raw) > limit:
        raise ValueError("Oversized RPC response")
    obj = json.loads(raw)
    if isinstance(obj, dict) and isinstance(obj.get("error"), dict):
        # Name the reason, for example a refused call or a request limit. Never print control characters.
        raise ValueError(f"{method} failed: {ascii(str(obj['error'].get('message')))[1:101]}")
    if (not isinstance(obj, dict) or obj.get("jsonrpc") != "2.0"
            or type(obj.get("id")) is not int or obj["id"] != 1
            or not isinstance(obj.get("result"), dict if method == "eth_getBlockByNumber" else str)):
        raise ValueError(f"{method} failed")
    return obj["result"]


@dataclass(frozen=True)
class Snapshot:
    code: bytes
    address: str | None = None
    block: str | None = None
    block_hash: str | None = None

    _observed: dict = field(default_factory=dict, init=False, compare=False, repr=False)

    def __post_init__(self):
        if self.address is self.block is self.block_hash is None:
            return
        _validate_address(self.address)
        if not isinstance(self.block, str) or not _QUANTITY.fullmatch(self.block):
            raise ValueError("Invalid RPC block number")
        _selector(self.block_hash)

    @property
    def provenance(self):
        if self.block is None:
            return "source=runtime"
        host = service()
        return f"block={self.block}" + (f" rpc={host}" if host else "")

    def observe(self, source: str) -> int:
        """Only chain sources reach here. Local expectations are never cached."""
        if self.address is None:
            raise ValueError(f"{source} requires a deployed address")
        if source not in self._observed:
            self._observed[source] = self._read(source)
        return self._observed[source]

    def dependency(self, source):
        """Strict address word. Refuse truncation, packed pointers and self-links."""
        slot = source.removeprefix("code:")
        address = self.observe("storage:" + slot)
        if not 0 < address < 2**160 or address == int(self.address, 16):
            raise ValueError("Expected a nonzero, distinct implementation address")
        return f"0x{address:040x}"

    def at(self, address):
        """Read a related deployment at this exact block, never at a new head."""
        return _deployed(address, self.block, self.block_hash)

    def _read(self, source):
        if source == "address":
            return int(self.address, 16)
        if source == "chainid":
            raw = rpc("eth_chainId", [])
            if not isinstance(raw, str) or not _QUANTITY.fullmatch(raw):
                raise ValueError("Invalid RPC chain ID")
        elif source.startswith("storage:"):
            slot = int(source.removeprefix("storage:"))
            raw = rpc("eth_getStorageAt", [self.address, hex(slot), _selector(self.block_hash)])
            if not isinstance(raw, str) or not _WORD.fullmatch(raw):
                raise ValueError(f"Expected a 32-byte storage word for slot {slot}")
        else:
            raise ValueError("Unknown observation")
        return int(raw, 16)


def _validate_address(address):
    if not isinstance(address, str) or not _ADDRESS.fullmatch(address):
        raise ValueError("Expected a 20-byte contract address")


def _selector(key):
    if not isinstance(key, str) or not _WORD.fullmatch(key):
        raise ValueError("Invalid RPC block hash")
    return {"blockHash": key, "requireCanonical": True}


def subject(target):
    if isinstance(target, Path):
        return Snapshot(read_runtime(target))
    _validate_address(target)
    head = rpc("eth_getBlockByNumber", ["latest", False])
    return _deployed(target, head.get("number"), head.get("hash"))


def _deployed(target, block, key):
    _validate_address(target)
    code = rpc("eth_getCode", [target, _selector(key)])
    if code == "0x":
        chain = "" if os.environ.get("ETH_RPC_URL") else " on Ethereum mainnet. Set ETH_RPC_URL for another chain"
        raise ValueError(f"No deployed code at this address{chain}")
    return Snapshot(runtime(code), target, block, key)
