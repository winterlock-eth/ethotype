"""Offline compilation of trusted author projects. Publishing never compiles a project."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from . import catalog, inputs as arguments, ipfs, library, property_dag

BUILD = Path(".ethotype-build.json")
STARTER = """import Bytecode

-- Example only. Replace this with the condition your application needs.
-- The definition must match the filename. If you rename SizeLimit,
-- rename SizeLimit.lean as well and update the path in ethotype.toml.
def SizeLimit (code : Demo.Code) : Prop := code.size < 512
"""


def init():
    files = {catalog.FILE: '[properties]\nsize-limit = "SizeLimit.lean"\n',
             Path("SizeLimit.lean"): STARTER}
    for path in (*files, BUILD):
        if path.exists() or path.is_symlink():
            raise ValueError(f"Refusing to overwrite {path}")
    for path, text in files.items():
        with path.open("x", encoding="utf-8") as f:
            f.write(text)
    print("Created ethotype.toml and SizeLimit.lean. Edit the rule, then run ethotype build.")


def inputs():
    entries = catalog.table(catalog.read_text())
    files = {}
    for label, spec in entries.items():
        if isinstance(spec, dict):
            if "file" not in spec or not spec.keys() <= {"file", "inputs", *catalog.TEXT}:
                raise ValueError(f"{label} needs file, and optionally inputs, summary and details")
            filename, names = spec["file"], spec.get("inputs", [])
            arguments.header(names)
        else:
            filename, names = spec, []
        if not isinstance(filename, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.lean", filename):
            raise ValueError(f"{label} must name a local Lean file such as SizeLimit.lean")
        path = Path(filename)
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"Expected a regular file in this directory for {label}")
        files[label] = [filename, sha256(path.read_bytes()).hexdigest(), *names]
    return files


def entries(terms):
    return {name: ipfs.cid(property_dag.predicate(data), ipfs.DAG) for name, data in terms.items()}


def described(terms):
    """The catalog to publish, with the descriptions and proof indexes from ethotype.toml."""
    result = catalog.Catalog(entries(terms), *catalog.extras())
    library.saw(catalog.FILE.name, result)
    return result


def snapshot(terms):
    return ipfs.cid(described(terms).raw())


def build():
    property_dag.check_installation()
    sources = inputs()
    if BUILD.is_symlink():
        raise ValueError(f"Refusing to replace a symlink at {BUILD}")
    if BUILD.exists():
        # This is the only file owned by the build command.
        if not BUILD.is_file() or not BUILD.read_bytes().startswith(b'{"catalog":'):
            raise ValueError(f"Refusing to overwrite unrelated {BUILD}")
    terms = {}
    with tempfile.TemporaryDirectory() as work:
        for i, (name, (filename, _, *names)) in enumerate(sorted(sources.items())):
            target = Path(work).resolve() / f"{i}.expr"
            result = subprocess.run([property_dag.ROOT / "lean/author", Path(filename).absolute(), target, *names],
                                    stdout=sys.stderr, timeout=360)
            if result.returncode:
                raise ValueError(f"Rejected {filename}")
            data = target.read_bytes()
            if arguments.names(data) != tuple(names):
                raise ValueError("Unexpected predicate input declarations")
            raw = property_dag.predicate(data)
            terms[name] = data
            print(f"{name} {ipfs.cid(raw, ipfs.DAG)} ({len(raw)} + {len(data)} bytes)", file=sys.stderr)
    if inputs() != sources:
        raise ValueError("Project changed while building. Run ethotype build again")
    key = snapshot(terms)
    # The cache is private to the working tree. Never upload source filenames or digests.
    artifact = {"catalog": key, "inputs": sources, "terms": {k: v.decode() for k, v in terms.items()}}
    with tempfile.NamedTemporaryFile(dir=".", delete=False) as tmp:
        tmp.write(catalog.canonical(artifact))
    staged = Path(tmp.name)
    try:
        staged.replace(BUILD)
    finally:
        staged.unlink(missing_ok=True)
    return key


def read():
    property_dag.check_installation()
    if not BUILD.is_file() or BUILD.is_symlink():
        raise ValueError("Run ethotype build in the trusted author project first")
    sources = inputs()
    if BUILD.stat().st_size > len(sources) * (2 * property_dag.MAX_EXPR + 1024):
        raise ValueError("Oversized build artifact")
    obj = json.loads(BUILD.read_bytes())
    if not isinstance(obj, dict) or obj.get("inputs") != sources:
        raise ValueError("Project changed. Run ethotype build again")
    data = obj.get("terms")
    if (not isinstance(data, dict) or data.keys() != sources.keys()
            or not all(isinstance(v, str) for v in data.values())):
        raise ValueError("Invalid project build")
    terms = {name: value.encode() for name, value in data.items()}
    for name, term in terms.items():
        if arguments.names(term) != tuple(sources[name][2:]):
            raise ValueError("Inconsistent predicate inputs. Run ethotype build again")
    if obj.get("catalog") != snapshot(terms):
        raise ValueError("Project changed. Run ethotype build again")
    return terms


def authored():
    if not catalog.FILE.is_file():
        return False
    values = catalog.table(catalog.read_text()).values()
    return any((isinstance(v, str) and v.endswith(".lean")) or
               (isinstance(v, dict) and "file" in v) for v in values)
