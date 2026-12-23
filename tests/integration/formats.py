"""The published formats of Ethotype, written a second time.

The tests compare the program with this module. It must never import or start the program.
"""
from base64 import b32decode, b32encode
from hashlib import sha256
import json
from pathlib import Path
import re
import zlib

ROOT = Path(__file__).resolve().parents[2]
RAW, DAG, PB = 0x55, 0x71, 0x70
# The Lean definitions that come with the program, as compressed blocks in decompression order.
MODELS = {"Bytecode": {"model": "bytecode/model.zlib"},
          "ExitModel": {"model": "exit/model.zlib", "tail": "exit/tail.zlib"}}


class Link(str):
    """A CID inside a DAG-CBOR block."""


def cid(data, codec=RAW):
    return "b" + b32encode(bytes([1, codec, 0x12, 32]) + sha256(data).digest()).decode().lower().rstrip("=")


def binary(key):
    return b32decode(key[1:].upper() + "=" * (-len(key[1:]) % 8))


def valid(key, codec=RAW):
    return re.fullmatch("b[a-z2-7]{58}", key) is not None and binary(key)[:4] == bytes([1, codec, 0x12, 32])


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")


def unpack(block):
    stream = zlib.decompressobj()
    data = stream.decompress(block)
    if not stream.eof or stream.unused_data:
        raise ValueError("Expected exactly one zlib stream")
    return data


def dag_cbor(value):
    """Canonical DAG-CBOR for the three kinds of values that Ethotype publishes."""
    def head(major, n):
        size = 0 if n < 24 else 1 if n < 1 << 8 else 2
        return bytes([major << 5 | (n if not size else 23 + size)]) + n.to_bytes(2, "big")[2 - size:]

    if isinstance(value, Link):
        data = b"\0" + binary(value)
        return head(6, 42) + head(2, len(data)) + data
    if isinstance(value, str):
        return head(3, len(value.encode())) + value.encode()
    keys = sorted(value, key=lambda key: (len(key), key))
    return head(5, len(value)) + b"".join(dag_cbor(key) + dag_cbor(value[key]) for key in keys)


def model_of(table):
    """The installed model for a predicate table."""
    return "ExitModel" if re.search(rb"^[cj] Exit\.", table, re.M) else "Bytecode"


def model_blocks(name):
    return {part: (ROOT / "lean" / file).read_bytes() for part, file in MODELS[name].items()}


def model_block(name):
    links = {part: Link(cid(block)) for part, block in model_blocks(name).items()}
    return dag_cbor({**links, "encoding": "pcc-ndjson-zlib-v0"})


def model_cid(name):
    return cid(model_block(name), DAG)


def property_block(table):
    return dag_cbor({"model": Link(model_cid(model_of(table))), "predicate": Link(cid(table))})


def property_cid(table):
    return cid(property_block(table), DAG)


def lookup_key(prop, digest):
    """Where a proof index lists the proof of this property for the runtime with this SHA-256."""
    return cid(b"pcc\0" + prop.encode() + bytes.fromhex(digest))


def guard(prop, code, proof, inputs, program):
    """What ethotype prepare writes. program is the code that Lean extracted from the proof."""
    return canonical({"format": "pcc-guard-v1", "property": prop, "runtime_sha256": sha256(code).hexdigest(),
                      "proof": cid(proof), "inputs": inputs, "program": program}) + b"\n"


def save_copy(folder, name, table):
    """What ethotype fetch writes, so that a test can use a published rule offline. Returns its CID."""
    key = property_cid(table)
    folder.mkdir()
    for file, data in {
        "ethotype.toml": f'# Saved by ethotype fetch\n[properties]\n{name} = "{key}"\n'.encode(),
        "statement.txt": b"Written by a test\n",
        "property.cbor": property_block(table),
        "predicate.expr": table,
        "definitions.ndjson": b"".join(map(unpack, model_blocks(model_of(table)).values())),
    }.items():
        (folder / file).write_bytes(data)
    return key
