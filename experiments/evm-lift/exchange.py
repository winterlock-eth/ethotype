"""Bounded transfer and local verification of the lifecycle rule and certificate."""
from base64 import b32encode
from hashlib import sha256
import json
from pathlib import Path
import zlib

from ethotype import content, identity, inputs, ipfs, predicate
from dependencies import REVISION, URL
from policy import PROPERTY

HERE = Path(__file__).resolve().parent
NAMES = ("storage:0", "wallet:signer")
LIMIT = 1536 * 1024
WIRE_LIMIT = 512 * 1024
RULE_LIMIT = 256 * 1024


def model_manifest(owner):
    sources = {"Model.lean": HERE / "Model.lean",
               "lean-toolchain": owner / "lean-toolchain",
               "lake-manifest.json": owner / "lake-manifest.json"}
    hashes = {name: sha256(path.read_bytes()).hexdigest() for name, path in sources.items()}
    return json.dumps({"format": "pcc-evm-experiment-v1", "winterlock": URL,
                       "revision": REVISION, "sources": hashes},
                      sort_keys=True, separators=(",", ":")).encode()


def descriptor(manifest, rule_cid):
    return (b"\xa2\x65model" + identity.link(content.cid(manifest)) +
            b"\x69predicate" + identity.link(rule_cid))


def fetch(manifest, proof_cid):
    root = ipfs.get(PROPERTY, 128)
    rule_id = "b" + b32encode(root[-36:]).decode().lower().rstrip("=")
    if not content.valid(rule_id) or root != descriptor(manifest, rule_id):
        raise ValueError("Unexpected model or property descriptor")
    if ipfs.get(content.cid(manifest), len(manifest)) != manifest:
        raise ValueError("Model manifest differs from the installation")
    return ipfs.get(rule_id, RULE_LIMIT), ipfs.get(proof_cid, WIRE_LIMIT)


def publish(files):
    for name in ("model.json", "property.expr", "proof.zlib"):
        print(f"Pinned {name} {ipfs.put(files[name])}", flush=True)
    print(f"Pinned property {ipfs.put(files['property.cbor'], content.DAG)}", flush=True)


def bounded_read(path, limit):
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    if not 0 < len(data) <= limit:
        raise ValueError(f"Empty or oversized {path.name}")
    return data


def inflate(data):
    stream = zlib.decompressobj()
    raw = stream.decompress(data, LIMIT + 1)
    if not stream.eof or stream.unused_data or not 0 < len(raw) <= LIMIT:
        raise ValueError("Invalid or oversized lifecycle proof")
    return raw


def local(directory, producer=False):
    rule = bounded_read(directory / "property.expr", RULE_LIMIT)
    if producer:
        proof = zlib.compress(bounded_read(directory / "proof.expr", LIMIT))
    else:
        proof = bounded_read(directory / "proof.zlib", WIRE_LIMIT)
    return rule, proof


def replay(work, lean, manifest, rule, proof, code):
    if not 0 < len(proof) <= WIRE_LIMIT or not 0 < len(rule) <= RULE_LIMIT:
        raise ValueError("Empty or oversized proof or property")
    if inputs.names(rule) != NAMES:
        raise ValueError("Unexpected input order")
    root = descriptor(manifest, content.cid(rule))
    prop = content.cid(root, content.DAG)
    if prop != PROPERTY:
        raise ValueError(f"Property {prop} differs from the wallet policy {PROPERTY}")
    raw = inflate(proof)
    (work / "property.expr").write_bytes(rule)
    (work / "proof.expr").write_bytes(raw)
    (work / "runtime.bin").write_bytes(code)
    print(f"Checking {prop} in the Lean kernel…", flush=True)
    lean("Verifier.Replay", run=True)
    program = (work / "checked.program").read_text()
    packet = predicate._package(PROPERTY, code, NAMES, proof, program)
    pin = content.cid(packet)
    print(f"Proof {content.cid(proof)} ({len(proof)} bytes compressed, {len(raw)} expanded)")
    print(f"Prepared {pin} ({len(packet)} bytes, program {program})", flush=True)
    return {"model.json": manifest, "property.cbor": root, "property.expr": rule,
            "proof.zlib": proof, "prepared.json": packet, "runtime.hex": (code.hex() + "\n").encode()}
