"""Offline compilation of trusted author projects. Publishing never compiles a project."""
from base64 import b64decode, b64encode
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib
import zlib

from . import cache, catalog, inputs as arguments, ipfs, library, models, property_dag
from .display import progress

BUILD = Path(".ethotype-build.json")
_built = set()  # Digests of what this process compiled.


class Outdated(ValueError):
    """There is no build of the current sources."""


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
    print("Created ethotype.toml and SizeLimit.lean, a first rule called size-limit. Edit it as you like.\n"
          "Then prove it for a contract with ethotype prove size-limit RUNTIME.hex")


def _source(filename, purpose):
    if not isinstance(filename, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.lean", filename):
        raise ValueError(f"{purpose} must name a local Lean file such as SizeLimit.lean")
    path = Path(filename)
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"Expected a regular file in this directory for {purpose}")
    return path


def model():
    """The Lean file with the author's own definitions, if ethotype.toml names one."""
    if not catalog.FILE.is_file():
        return None
    filename = tomllib.loads(catalog.read_text()).get("model")
    if filename is None:
        return None
    path = _source(filename, "model")
    if path.stem in ("Bytecode", "ExitModel", "Predicate", "Proof", "Question", "Target", "Verify") or path.stem.startswith("Pcc"):
        raise ValueError(f"Rename {filename}. Ethotype uses that name itself")
    return path


def inputs():
    entries = catalog.table(catalog.read_text())
    files = {}
    for label, spec in entries.items():
        if isinstance(spec, dict):
            if "file" not in spec or not spec.keys() <= {"file", "inputs", *catalog.TEXT}:
                raise ValueError(f"{label} needs file, and optionally inputs, summary, fail and details")
            filename, names = spec["file"], spec.get("inputs", [])
            arguments.header(names)
        else:
            filename, names = spec, []
        files[label] = [filename, sha256(_source(filename, label).read_bytes()).hexdigest(), *names]
    if own := model():
        # No label can contain a dot.
        files[own.name] = [own.name, sha256(own.read_bytes()).hexdigest()]
    return files


def _export(source, quiet, *args):
    """Compile trusted code. In quiet mode, show the output only if it fails."""
    result = subprocess.run([sys.executable, "-IB", property_dag.ROOT / "lean/export", *args], timeout=360,
                            stdout=subprocess.PIPE if quiet else sys.stderr, stderr=subprocess.STDOUT if quiet else None)
    if result.returncode:
        raise ValueError(f"Rejected {source}\n{(result.stdout or b'').decode(errors='replace').strip()}".rstrip())


def _define(own, work, quiet):
    """Compile the author's model into one block."""
    target = work / "definitions.ndjson"
    _export(own, quiet, "--define", own.absolute(), target)
    block = zlib.compress(target.read_bytes(), level=9)
    if len(block) > ipfs.MAX_BLOCK:
        raise ValueError(f"The definitions in {own} exceed 1 MiB compressed")
    return block


def entries(terms):
    return {name: ipfs.cid(property_dag.predicate(data), ipfs.DAG) for name, data in terms.items()}


def described(terms):
    """The catalog to publish, with the descriptions and proof indexes from ethotype.toml."""
    result = catalog.Catalog(entries(terms), *catalog.extras())
    library.saw(catalog.FILE.name, result)
    return result


def snapshot(terms):
    return ipfs.cid(described(terms).raw())


def _remember(raw):
    """Note privately that this user compiled these rules here. A project from somewhere else
    could bring a build file that doesn't match its own sources."""
    digest = sha256(raw).hexdigest()
    _built.add(digest)
    try:
        if root := cache.directory("builds"):
            cache.write(root, digest, b"")
    except (OSError, RuntimeError):
        pass  # Then the next command compiles again.


def _compiled_here(raw):
    digest = sha256(raw).hexdigest()
    root = cache.directory("builds")
    return digest in _built or root is not None and (root / digest).is_file()


def build(quiet=False):
    property_dag.check_installation()
    sources = inputs()
    if BUILD.is_symlink():
        raise ValueError(f"Refusing to replace a symlink at {BUILD}")
    if BUILD.exists():
        # This is the only file owned by the build command.
        if not BUILD.is_file() or not BUILD.read_bytes().startswith(b'{"catalog":'):
            raise ValueError(f"Refusing to overwrite unrelated {BUILD}")
    terms, own = {}, model()
    with tempfile.TemporaryDirectory() as work:
        work = Path(work).resolve()
        block = _define(own, work, quiet) if own else None
        extra = ["--model", own.absolute(), work / "definitions.ndjson"] if own else []
        for i, (name, (filename, _, *names)) in enumerate(sorted(sources.items())):
            if own and name == own.name:
                continue
            target = work / f"{i}.expr"
            _export(filename, quiet, *extra, "--author", Path(filename).absolute(), target, *names)
            data = target.read_bytes()
            if Path(f"{target}.model").exists():
                data = models.pin(data, (block,))
            if arguments.names(data) != tuple(names):
                raise ValueError("Unexpected predicate input declarations")
            raw = property_dag.predicate(data)
            terms[name] = data
            if not quiet:
                print(f"{name} {ipfs.cid(raw, ipfs.DAG)} ({len(raw)} + {len(data)} bytes)", file=sys.stderr)
    if inputs() != sources:
        raise ValueError("Project changed while building. Run ethotype build again")
    key = snapshot(terms)
    # The cache is private to the working tree. Never upload source filenames or digests.
    artifact = {"catalog": key, "inputs": sources, "terms": {k: v.decode() for k, v in terms.items()}}
    if own:
        artifact["model"] = {"block": b64encode(block).decode(),
                             "labels": [name for name, term in terms.items() if isinstance(term, models.Rule)]}
    raw = catalog.canonical(artifact)
    with tempfile.NamedTemporaryFile(dir=".", delete=False) as tmp:
        tmp.write(raw)
    staged = Path(tmp.name)
    try:
        staged.replace(BUILD)
    finally:
        staged.unlink(missing_ok=True)
    _remember(raw)
    return key


def read():
    property_dag.check_installation()
    if not BUILD.is_file() or BUILD.is_symlink():
        raise Outdated("The rules in this directory are not compiled yet. Run ethotype build if you trust them")
    sources = inputs()
    if BUILD.stat().st_size > len(sources) * (2 * property_dag.MAX_EXPR + 1024) + 2 * ipfs.MAX_BLOCK:
        raise ValueError("Oversized build artifact")
    raw = BUILD.read_bytes()
    if not _compiled_here(raw):
        raise Outdated("The rules in this directory were compiled somewhere else. Run ethotype build if you trust them")
    obj = json.loads(raw)
    if not isinstance(obj, dict) or obj.get("inputs") != sources:
        raise Outdated("Project changed. Run ethotype build again")
    data = obj.get("terms")
    own = model()
    if (not isinstance(data, dict) or data.keys() != sources.keys() - ({own.name} if own else set())
            or not all(isinstance(v, str) for v in data.values())):
        raise ValueError("Invalid project build")
    terms = {name: value.encode() for name, value in data.items()}
    if own:
        block = b64decode(obj["model"]["block"])
        terms |= {name: models.pin(terms[name], (block,)) for name in obj["model"]["labels"]}
    for name, term in terms.items():
        if arguments.names(term) != tuple(sources[name][2:]):
            raise ValueError("Inconsistent predicate inputs. Run ethotype build again")
    if obj.get("catalog") != snapshot(terms):
        raise Outdated("Project changed. Run ethotype build again")
    return terms


def current(require):
    """The rules as they are now. Compiles them if they changed, like any build tool does."""
    try:
        return read()
    except Outdated:
        require()
        progress("Building the rules in ethotype.toml…")
        build(quiet=True)
        return read()


def authored():
    if not catalog.FILE.is_file():
        return False
    values = catalog.table(catalog.read_text()).values()
    return any((isinstance(v, str) and v.endswith(".lean")) or
               (isinstance(v, dict) and "file" in v) for v in values)
