"""Proof encoding and subject binding shared by publishers, discovery and offline replay."""
from hashlib import sha256
import zlib

from . import content, inputs, models

MAX_NODES = 32
MAX_PREMISES = 8
MAX_PROOF = 1 << 20  # Same limit as the Lean verifier.


def unpack(data):
    # Exactly one complete zlib stream. Never flush potentially unbounded output.
    stream = zlib.decompressobj()
    raw = stream.decompress(data, MAX_PROOF + 1)
    if not stream.eof or stream.unused_data or not 0 < len(raw) <= MAX_PROOF:
        raise ValueError("Invalid or oversized proof stream")
    return raw


def _header(code, kind):
    return f"proof-v2 {kind} {len(code)} {sha256(code).hexdigest()}".encode()


def bind(paths, index, term):
    """Resolve the premise's relative paths within the parent's declared subjects."""
    child, scalars = inputs.split(inputs.names(term))
    if scalars or models.select(term) != models.BYTECODE:
        raise ValueError("Premises must be Bytecode properties without scalar inputs")
    if not 0 <= index <= len(paths):
        raise ValueError("Unknown premise subject")
    prefix = paths[index - 1] + "/" if index else ""
    try:
        return (index, *(paths.index(prefix + path) + 1 for path in child))
    except ValueError:
        raise ValueError("Premise requires an undeclared code path") from None


def csv(items):
    return ",".join(map(str, items))


def reference(binding, key):
    return f"{csv(binding)}:{key}"


def premises(raw, code):
    """Parse hints only. The offline verifier rechecks the bindings before Lean replay."""
    line, newline, _ = raw[:715].partition(b"\n")
    prefix = _header(code, "LINK") + b" "
    if not newline or not line.startswith(prefix):
        raise ValueError("Wrong link target")
    index, *refs = line[len(prefix):].decode("ascii").split(" ")
    if index != "-" and (len(index) > 5 or not index.isdecimal()):
        raise ValueError("Invalid evaluator index")
    if not 1 <= len(refs) <= MAX_PREMISES:
        raise ValueError("Expected 1–8 premise references")
    result = []
    for ref in refs:
        field, _, key = ref.partition(":")
        fields = field.split(",")
        if (not content.valid(key, content.DAG) or len(set(fields)) != len(fields)
                or any(x not in tuple("012345678") for x in fields)):
            raise ValueError("Invalid premise reference")
        result.append((tuple(map(int, fields)), key))
    return result


def subjects(paths, positions, local, term):
    """Map one premise into the original wallet observations."""
    if bind(paths, local[0], term) != local:
        raise ValueError("Premise subject mismatch")
    return tuple(positions[i] for i in local)
