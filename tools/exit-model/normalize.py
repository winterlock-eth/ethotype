"""Model-specific reindexing of full Lean 4.36 NDJSON. Only run on the reviewed local model."""
import argparse
import json
import subprocess
import zlib
from functools import lru_cache
from pathlib import Path


def compact(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def split_export(path, source, roots):
    # The upstream QED delta writer cannot emit the propext axiom in a full export.
    # Work with the full exporter rows and QED's exact dependency sets instead.
    rows = [None] + [json.loads(row) for row in path.read_bytes().splitlines()]
    tables = {t: {line[t]: line for line in rows[1:] if t in line} for t in ("in", "ie", "il")}
    emitted = {t: {} for t in tables}
    out = bytearray()

    def emit(row):
        out.extend(compact(row) + b"\n")

    @lru_cache(None)
    def remap(table, old):
        if table != "ie" and old == 0:
            return 0
        row = dict(tables[table][old])
        del row[table]
        value = visit(row)
        key = compact(value)
        seen = emitted[table]
        if key not in seen:
            seen[key] = len(seen) + (0 if table == "ie" else 1)
            emit({**value, table: seen[key]})
        return seen[key]

    def visit(o):
        result = {}
        for k, v in sorted(o.items()):
            if k in ("forallE", "lam", "letE"):
                v = {**v, "name": 0}  # Lean uses de Bruijn indices
            if k in ("type", "body", "value", "struct", "arg", "fn", "rhs"):
                v = remap("ie", v)
            elif k in ("name", "ctor", "pre", "induct", "typeName", "param"):
                v = remap("in", v)
            elif k in ("sort", "succ"):
                v = remap("il", v)
            elif k in ("us", "max", "imax"):
                v = [remap("il", i) for i in v]
            elif k in ("levelParams", "all"):
                v = [remap("in", i) for i in v]
            elif k in ("ctors", "recs", "types", "rules"):
                v = [visit(i) if isinstance(i, dict) else remap("in", i) for i in v]
            elif isinstance(v, dict):
                v = visit(v)
            elif isinstance(v, list):
                raise ValueError(f"Unknown list {k}")
            result[k] = v
        return result

    emit(rows[1])
    included = set()
    for name in roots:
        lines = set(source[name]["lines"])
        if not included < lines:
            raise ValueError(f"{name} does not extend the preceding export")
        for i in sorted(lines - included):
            emit(visit(rows[i]))
        yield bytes(out)
        out.clear()
        included = lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reader")
    parser.add_argument("directory", type=Path)
    parser.add_argument("--model", choices=("bytecode", "exit"), required=True)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()

    roots = {
        "bytecode": {"Demo.Code.boundary": "model.zlib"},
        "exit": {"Exit.run": "model.zlib", "Exit.Policy": "tail.zlib"},
    }[args.model]

    def inspect(path):
        return json.loads(subprocess.check_output([args.reader, path, *roots]))

    original = Path("Root.ndjson")
    source = inspect(original)
    chunks = {}
    for name, data in zip(roots.values(), split_export(original, source, roots), strict=True):
        path = args.directory / name
        encoded = zlib.compress(data, level=9)
        if not args.write and path.read_bytes() != encoded:
            raise SystemExit(f"{path} differs from the rebuilt model")
        chunks[path] = encoded
        print(f"{args.model}/{name} {len(data)} bytes, compressed to {len(encoded)} bytes")

    rebuilt = Path("Recovered.ndjson")
    rebuilt.write_bytes(b"".join(zlib.decompress(b) for b in chunks.values()))
    recovered = inspect(rebuilt)
    for name in roots:
        for field in ("hashes", "axioms"):
            if source[name][field] != recovered[name][field]:
                raise SystemExit(f"QED {field} changed for {name}")
        print(name, recovered[name]["hashes"][name])
    declarations = recovered[next(reversed(roots))]["hashes"].keys()
    if len(declarations) != recovered["count"]:
        raise SystemExit("Recovered export has unexpected declarations")
    if args.model == "bytecode":
        required = {"Demo.Code", "Demo.Code.mk", "Demo.Code.size", "Demo.Code.bytes",
                    "Demo.Code.read", "Demo.Code.boundary"}
        if not required <= declarations or any(n.startswith("Exit.") for n in declarations):
            raise SystemExit("Bytecode model must expose code operations independently of Exit")
    print(f"QED matched all {recovered['count']} reachable declarations")

    if args.write:
        args.directory.mkdir(exist_ok=True)
        for path, data in chunks.items():
            path.write_bytes(data)


if __name__ == "__main__":
    main()
