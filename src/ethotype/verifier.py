"""Offline Lean replay. The caller chooses the property and supplies trusted observations."""
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
import zlib

from ethotype.lean.modules import private_cache
from ethotype.lean.runtime import MAX_RUNTIME
from . import composition, identity, inputs, models, predicate

MAX_BATCH = 100
CHECKER = identity.ROOT / "lean/check"


@dataclass(frozen=True)
class Claim:
    """One predicate table and compressed proof block, applied to ordered code positions."""
    positions: tuple[int, ...]
    rule: bytes
    proof: bytes


def _replay(work, action, rule, code, raw, values=()):
    predicate, source, evidence = work / "predicate.expr", work / "code.hex", work / "evidence.pcc"
    predicate.write_bytes(rule)
    source.write_text(code.hex())
    evidence.write_bytes(raw)
    return subprocess.run([CHECKER, *models.stage(rule, work), action, predicate, source, evidence, *map(str, values)],
                          capture_output=True, timeout=240)


def prepare(prop, code, claim):
    """Check a standalone scalar theorem and its extracted program once."""
    if (type(code) is not bytes or not 1 <= len(code) <= MAX_RUNTIME
            or claim.positions != (0,) or not isinstance(claim.rule, bytes)
            or type(claim.proof) is not bytes or len(claim.proof) > 1 << 20
            or identity.property_id(claim.rule) != prop):
        raise ValueError("Expected a standalone claim for the selected property and runtime")
    paths, names = inputs.split(inputs.names(claim.rule))
    if paths or not names:
        raise ValueError("Preparation requires a single runtime and scalar inputs")
    identity.check_installation()
    raw = composition.unpack(claim.proof)
    with tempfile.TemporaryDirectory() as tmp:
        proc = _replay(Path(tmp), "prepare", claim.rule, code, raw)
    if proc.returncode or not proc.stdout.startswith(b"PROGRAM ") or not proc.stdout.endswith(b"\n"):
        raise ValueError("Lean could not prepare this proof. Check the runtime and supported comparisons")
    program = proc.stdout[8:-1].decode("ascii")
    return predicate._package(prop, code, names, claim.proof, program)


def _single(work, rule, code, raw, values):
    proc = _replay(work, "verify", rule, code, raw, values)
    # A compiler error can also exit 1. Only a checked refutation yields FAIL.
    return {(0, b"PASS\n"): (0,), (1, b"FAIL\n"): (1,)}.get((proc.returncode, proc.stdout))


def _graph(work, codes, rows, claims):
    """Reconstruct edges from the supplied blocks. Never trust a resolver's graph manifest."""
    for i, code in enumerate(codes):
        (work / f"c{i}.hex").write_text(code.hex())
        (work / f"c{i}.digest").write_text(sha256(code).hexdigest())
    (work / "values").write_text("".join(" ".join(map(str, row)) + "\n" for row in rows))
    rules, indices, graph = {}, {}, []
    for i, claim in enumerate(claims):
        rule, positions = claim.rule, claim.positions
        paths, scalars = inputs.split(inputs.names(rule))
        if (models.select(rule) != models.BYTECODE or len(positions) != 1 + len(paths)
                or len(set(positions)) != len(positions)
                or any(type(j) is not int or not 0 <= j < len(codes) for j in positions)
                or (scalars and i != len(claims) - 1)):
            raise ValueError("Invalid graph subject or predicate")
        prop = identity.property_id(rule)
        if (prop, positions) in indices:
            raise ValueError("Duplicate claim")
        raw = composition.unpack(claim.proof)
        deps = []
        if raw.startswith(b"proof-v2 LINK "):
            for local, child in composition.premises(raw, codes[positions[0]]):
                selected = composition.subjects(paths, positions, local, rules[child])
                deps.append(indices[child, selected])
        rules[prop] = rule
        indices[prop, positions] = i
        (work / f"n{i}.expr").write_bytes(rule)
        (work / f"n{i}.pcc").write_bytes(raw)
        graph.append(f"{composition.csv(positions)} {composition.csv(deps) or '-'}\n")
    (work / "graph").write_text("".join(graph))
    run = subprocess.run([CHECKER, "link-check", work], capture_output=True, timeout=240)
    lines = run.stdout.splitlines()
    if run.returncode or len(lines) != len(rows) or any(x not in (b"PASS", b"FAIL") for x in lines):
        return None
    return tuple(int(x == b"FAIL") for x in lines)


def verify(prop, codes, rows, claims):
    """Return one status per observation row. 0 passes, 1 refutes, 2 is unknown.

    The expected property CID is independent of the untrusted claims, in dependency
    order with the root last. Codes and scalar rows follow the property's input order.
    """
    if not 1 <= len(rows) <= MAX_BATCH:
        raise ValueError("Expected 1–100 observation rows")
    unknown = (2,) * len(rows)
    try:
        if not 1 <= len(claims) <= composition.MAX_NODES or any(
                not isinstance(c, Claim) or not isinstance(c.rule, bytes) or type(c.proof) is not bytes
                or len(c.proof) > 1 << 20 or type(c.positions) is not tuple for c in claims):
            return unknown
        identity.check_installation()
        root = claims[-1]
        paths, scalars = inputs.split(inputs.names(root.rule))
        if (identity.property_id(root.rule) != prop or len(codes) != len(paths) + 1
                or root.positions != tuple(range(len(codes)))
                or any(type(c) is not bytes or not 1 <= len(c) <= MAX_RUNTIME for c in codes)):
            return unknown
        for row in rows:
            if len(row) != len(scalars) or any(type(n) is not int or not 0 <= n < 2**256 for n in row):
                return unknown
        private_cache()  # Tells the user if it is refused. The output of the checker stays hidden.
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            if len(claims) == 1:
                if paths or len(rows) != 1:
                    return unknown
                raw = composition.unpack(root.proof)
                return _single(work, root.rule, codes[0], raw, rows[0]) or unknown
            return _graph(work, codes, rows, claims) or unknown
    except (ValueError, KeyError, TypeError, OSError, zlib.error, subprocess.SubprocessError):
        return unknown
