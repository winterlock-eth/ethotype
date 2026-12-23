"""Read verified blocks via HTTPS. Use a Kubo node only when the user has configured one."""
from pathlib import Path
import fcntl
import json
import os
import re
import secrets
import subprocess

from . import gateway
from .content import DAG, PB, RAW, cid, valid


class IpfsError(ValueError):
    pass


MAX_BLOCK = 1 << 20


def _run(*args, data=b"", timeout=12):
    try:
        proc = subprocess.run(["ipfs", f"--timeout={timeout}s", *args], input=data,
                              capture_output=True, timeout=timeout + 2)
    except FileNotFoundError as e:
        raise IpfsError("IPFS_PATH is set, but the ipfs command from Kubo is not installed.") from e
    except (OSError, subprocess.TimeoutExpired) as e:
        raise IpfsError(f"Kubo unavailable: {e}") from e
    if proc.returncode:
        if b"no IPFS repo found" in proc.stderr:
            raise IpfsError("There is no IPFS repository at IPFS_PATH. For a new node, "
                            "run ipfs init and then ipfs daemon.")
        raise IpfsError(proc.stderr.decode(errors="replace").strip()[:300] or "Kubo failed")
    return proc.stdout


def _text(*args, **kwargs):
    return _run(*args, **kwargs).decode("ascii").strip()


def require_publisher():
    """Fail before compiling a proof or creating a key. An ipfs program on this machine is no consent to use it."""
    if not use_kubo():
        raise IpfsError("Publishing uses your own IPFS node, and none is configured. Start your node with ipfs daemon "
                        'and set IPFS_PATH to its repository, for example export IPFS_PATH="$HOME/.ipfs". '
                        "To share a proof as a file instead, use ethotype prove.")
    try:
        _run("swarm", "addrs", "local")
    except IpfsError as err:
        raise IpfsError(f"The IPFS node in IPFS_PATH does not answer. Start it with ipfs daemon. {err}") from err


def put(data: bytes, codec=RAW) -> str:
    if len(data) > MAX_BLOCK:
        raise IpfsError("Block exceeds 1 MiB")
    key = _text("block", "put", "--pin", f"--cid-codec={codec}", "--mhtype=sha2-256", data=data)
    if key != cid(data, codec):
        raise IpfsError("Kubo returned an unexpected CID")
    return key


def use_kubo():
    # Only these settings select a node. A selected one must never leak misses to public gateways.
    return bool(os.environ.get("IPFS_PATH") or os.environ.get("LIBP2P_FORCE_PNET") == "1")


def get(key: str, limit: int = MAX_BLOCK) -> bytes:
    if limit < 0:
        raise IpfsError("Invalid block size limit")
    codec = DAG if valid(key, DAG) else RAW
    if not valid(key, codec):
        raise IpfsError("Expected a raw or DAG-CBOR CIDv1 with a SHA-256 digest")
    if not use_kubo():
        try:
            return gateway.read(key, codec, min(MAX_BLOCK, limit))[0]
        except ValueError as err:
            raise IpfsError(str(err)) from err
    # Read a single Bitswap block. Never traverse a caller-supplied UnixFS tree.
    data = _run("block", "get", key, timeout=75)
    if len(data) > min(MAX_BLOCK, limit) or cid(data, codec) != key:
        raise IpfsError("Oversized block or content does not match CID")
    return data


def marker(property_cid: str, runtime_sha256: str) -> bytes:
    if not valid(property_cid, DAG) or not re.fullmatch("[0-9a-f]{64}", runtime_sha256):
        raise IpfsError("Invalid discovery key")
    return b"pcc\0" + property_cid.encode() + bytes.fromhex(runtime_sha256)


NAME = re.compile(r"k51[a-z0-9]{59}")
MAX_INDEXES = 32
MAX_ENTRIES = 8192


def is_index(value):
    return valid(value, DAG) or valid(value, PB) or isinstance(value, str) and bool(NAME.fullmatch(value))


def _snapshot(entries):
    # Direct IPLD links let a mirror retain the index and proofs with one pin.
    data = json.dumps({"format": "pcc-index-v1", **entries}).encode()
    root = _text("dag", "put", "--pin", "--store-codec=dag-cbor", data=data)
    if not valid(root, DAG):
        raise IpfsError("Expected a DAG-CBOR proof index")
    return root


def _publish(label, root):
    _run("name", "publish", f"--key={label}", "--ttl=1m", f"/ipfs/{root}", timeout=120)


def init_index():
    """Create a new secondary IPNS name. Never publish under the node identity."""
    require_publisher()
    label = "pcc-" + secrets.token_hex(16)
    name = _text("key", "gen", "--type=ed25519", label)
    if not NAME.fullmatch(name):
        raise IpfsError("Unexpected IPNS key identifier")
    _publish(label, _snapshot({}))
    return name


def publisher_label(name):
    if not NAME.fullmatch(name):
        raise IpfsError("Set ETHOTYPE_PUBLISH_INDEX to the name printed by ethotype init --index")
    keys = json.loads(_run("key", "ls", "--enc=json"))["Keys"]
    for key in keys:
        if key["Id"] == name and re.fullmatch(r"pcc-[a-f0-9]{32}", key["Name"]):
            return key["Name"]
    raise IpfsError("ETHOTYPE_PUBLISH_INDEX must be a secondary key created by ethotype init --index on this node")


def _entries(name):
    # Read the last locally signed version, even after a network timeout.
    path = _text("--offline", "name", "resolve", "--recursive=false", name)
    root = path.removeprefix("/ipfs/")
    if path != f"/ipfs/{root}" or not valid(root, DAG):
        raise IpfsError("Refusing to overwrite an unrelated IPNS record")
    obj = json.loads(_run("--offline", "dag", "get", root))
    if (not isinstance(obj, dict) or obj.pop("format", None) != "pcc-index-v1"
            or any(not valid(key) or not isinstance(link, dict) or set(link) != {"/"}
                   or not valid(link["/"]) for key, link in obj.items())):
        raise IpfsError("Refusing to overwrite an unrelated IPNS record")
    return obj


def announce(property_cid: str, runtime_sha256: str, proof_cid: str) -> str:
    """Pin an immutable index. Updating a separate publisher name is opt-in."""
    key = cid(marker(property_cid, runtime_sha256))
    if not valid(proof_cid):
        raise IpfsError("Invalid proof CID")
    name = os.environ.get("ETHOTYPE_PUBLISH_INDEX")
    if name is None:
        return _snapshot({key: {"/": proof_cid}})
    label = publisher_label(name)
    # Serialize read/modify/publish across this user's concurrent CLI processes.
    state = Path(os.environ.get("XDG_STATE_HOME") or Path.home() / ".local/state") / "pcc"
    state.mkdir(mode=0o700, parents=True, exist_ok=True)
    with (state / (name + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        entries = _entries(name)
        entries[key] = {"/": proof_cid}
        if len(entries) > MAX_ENTRIES:
            raise IpfsError("Proof index is full. Start another with ethotype init --index")
        root = _snapshot(entries)
        _publish(label, root)
        return root


def indexes(named=(), known=()):
    """The user's choice, then the catalog in use. Other known catalogs only help without a choice."""
    chosen = os.environ.get("ETHOTYPE_INDEXES")
    if chosen is None:
        return tuple(dict.fromkeys((*named, *known)))[:MAX_INDEXES]
    first = chosen.split(",")
    if len(first) > MAX_INDEXES or not all(map(is_index, first)):
        raise IpfsError("Set ETHOTYPE_INDEXES to 1–32 comma-separated index CIDs or IPNS names")
    return tuple(dict.fromkeys((*first, *named)))


def _lookup(source, key):
    if not use_kubo():
        codec = None if NAME.fullmatch(source) else DAG if valid(source, DAG) else PB
        return gateway.lookup(source, codec, key, MAX_BLOCK)
    root = source
    if NAME.fullmatch(source):
        path = _text("name", "resolve", "--recursive=false", "--nocache", source, timeout=15)
        root = path.removeprefix("/ipfs/")
        if path != f"/ipfs/{root}" or not (valid(root, DAG) or valid(root, PB)):
            return None
    path = _text("resolve", f"/ipfs/{root}/{key}", timeout=15)
    proof = path.removeprefix("/ipfs/")
    return proof if path == f"/ipfs/{proof}" and valid(proof) else None


def discover(property_cid: str, runtime_sha256: str, named=(), known=()):
    """Read one direct link per index. Only the verifier accepts a proof."""
    key = cid(marker(property_cid, runtime_sha256))
    seen = set()
    error = None
    for source in indexes(named, known):
        try:
            proof = _lookup(source, key)
        except ValueError as err:
            error = err
            continue
        if proof and proof not in seen:
            seen.add(proof)
            yield proof
    if error and not seen and not use_kubo():
        raise IpfsError(f"Could not read proof index. {error}") from error
