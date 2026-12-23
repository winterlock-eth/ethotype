"""Transfer a property and its model as bounded, explicit IPFS links."""
from base64 import b32encode
import zlib

from . import ipfs, models
from .identity import ROOT, check_installation, index, link, model_cid, predicate, prefix
from .models import MAX_EXPR


def fetch(key: str) -> bytes:
    if not ipfs.valid(key, ipfs.DAG):
        raise ValueError("Expected a DAG-CBOR property CID")
    raw = ipfs.get(key, 128)
    check_installation()
    expression = "b" + b32encode(raw[-36:]).decode().lower().rstrip("=")
    if not ipfs.valid(expression) or not any(
            raw == prefix(model) + link(expression) for model in models.INSTALLED):
        raise ValueError("Invalid predicate link or unsupported model")
    data = ipfs.get(expression, MAX_EXPR)
    if predicate(data) != raw:
        raise ValueError("Mismatched predicate or model")
    return data


def definitions(key):
    model = models.select(fetch(key))
    manifest = index(model)
    if ipfs.get(model_cid(model), len(manifest)) != manifest:
        raise ValueError("Incorrect definitions manifest")
    export = bytearray()
    for _, part, size in model.parts:
        stream = zlib.decompressobj()
        data = stream.decompress(ipfs.get(part), size + 1)
        if not stream.eof or stream.unused_data or len(data) != size:
            raise ValueError("Invalid Lean export chunk")
        export.extend(data)
    return bytes(export)


def publish_definitions(required):
    check_installation()
    chunks = {}
    for model in required:
        for name, key, _ in model.parts:
            if key in chunks:
                continue
            path = ROOT / "lean" / model.directory / f"{name}.zlib"
            data = path.read_bytes() if path.exists() else ipfs.get(key)
            if ipfs.cid(data) != key:
                raise ValueError(f"Incorrect bundled {model.module} export")
            chunks[key] = data
    for data in chunks.values():
        ipfs.put(data)
    for model in required:
        ipfs.put(index(model), ipfs.DAG)
