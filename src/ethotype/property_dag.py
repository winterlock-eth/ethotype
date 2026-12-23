"""Transfer a property and its model as bounded, explicit IPFS links."""
from base64 import b32encode

from . import ipfs, models
from .identity import ROOT, check_installation, index, model_cid, predicate, root
from .models import MAX_EXPR


def _cid(raw):
    return "b" + b32encode(raw).decode().lower().rstrip("=")


def _blocks(key):
    """Fetch the blocks of a model that is not installed. Accept only the canonical list of links."""
    raw = ipfs.get(key, 256)
    for names in models.NAMES:
        parts, pos = [], 1
        for name in reversed(names):
            pos += 1 + len(name) + 5
            parts.insert(0, (name, _cid(raw[pos:pos + 36]), 0))
            pos += 36
        if all(ipfs.valid(part) for _, part, _ in parts) and index(models.Model("", "", tuple(parts))) == raw:
            return tuple(ipfs.get(part) for _, part, _ in parts)
    raise ValueError("Unknown kind of Lean definitions")


def fetch(key: str) -> bytes:
    if not ipfs.valid(key, ipfs.DAG):
        raise ValueError("Expected a DAG-CBOR property CID")
    raw = ipfs.get(key, 128)
    check_installation()
    model, expression = _cid(raw[12:48]), _cid(raw[-36:])
    if not ipfs.valid(expression) or not ipfs.valid(model, ipfs.DAG) or raw != root(model, expression):
        raise ValueError("Invalid property. Expected links to a predicate and its model")
    data = ipfs.get(expression, MAX_EXPR)
    if model not in map(model_cid, models.INSTALLED):
        data = models.pin(data, _blocks(model))
    if predicate(data) != raw:
        raise ValueError("Mismatched predicate or model")
    return data


def definitions(key):
    model = models.select(fetch(key))
    if model.blocks:
        return b"".join(map(models.unpack, model.blocks))
    manifest = index(model)
    if ipfs.get(model_cid(model), len(manifest)) != manifest:
        raise ValueError("Incorrect definitions manifest")
    export = bytearray()
    for _, part, size in model.parts:
        data = models.unpack(ipfs.get(part), size)
        if len(data) != size:
            raise ValueError("Invalid Lean export chunk")
        export.extend(data)
    return bytes(export)


def publish_definitions(required):
    check_installation()
    chunks = {}
    for model in required:
        if model.blocks:
            chunks.update(zip((key for _, key, _ in model.parts), model.blocks, strict=True))
            continue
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
