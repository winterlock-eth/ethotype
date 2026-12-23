"""Derive the property CID from a predicate and its reviewed model, entirely offline."""
from base64 import b32decode
from hashlib import sha256
from pathlib import Path

from . import models
from .content import DAG, cid

ROOT = Path(__file__).resolve().parent
# Regenerate and compare with tools/exit-model/check before changing these bindings.
SOURCES = {
    "lean/lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lean/Bytecode.lean": "b29fdcf3266c84120e404e5dfdad04253d7432feae1c4e5442d03dcfe87c4b3c",
    "lean/ExitModel.lean": "9f9385a01524f6958cf432c2791b983110bcc99872680473815f5e4ca58894da",
}


def link(key):
    # DAG-CBOR tag 42, byte string of length 37, identity prefix and binary CID.
    return b"\xd8\x2a\x58\x25\x00" + b32decode(key[1:].upper() + "======")


def index(model):
    # Canonical DAG-CBOR key order is tail (when present), model, encoding.
    links = b"".join(bytes([0x60 + len(name)]) + name.encode() + link(key)
                     for name, key, _ in reversed(model.parts))
    return bytes([0xa1 + len(model.parts)]) + links + b"\x68encoding\x72pcc-ndjson-zlib-v0"


def model_cid(model):
    return cid(index(model), DAG)


def root(model, expression):
    """The block behind a property CID links exactly two things."""
    return b"\xa2\x65model" + link(model) + b"\x69predicate" + link(expression)


def predicate(data: bytes) -> bytes:
    return root(model_cid(models.select(data)), cid(data))


def property_id(data: bytes) -> str:
    return cid(predicate(data), DAG)


def check_installation():
    for path, digest in SOURCES.items():
        if sha256((ROOT / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"{path} differs from the reviewed model")
