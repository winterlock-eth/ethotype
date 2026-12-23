"""Offline browsing hints. Never use these records for property resolution."""
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile

from . import bundle, catalog, domains

STARTER = "winterlock.app"
SNAPSHOT = Path(__file__).with_name("winterlock.toml")


def directory():
    if os.environ.get("ETHOTYPE_NO_CACHE") == "1":
        return None
    base = Path(os.environ.get("XDG_CACHE_HOME", ""))
    if not base.is_absolute():
        base = Path.home() / ".cache"
    root = base / "ethotype/library"
    if root.is_symlink() or root.parent.is_symlink():
        return None
    if root.exists():
        info = root.stat()
        if info.st_uid != os.getuid() or info.st_mode & 0o077:
            return None
    return root


def _write(filename, data):
    # One atomic file per item. Concurrent commands never replace the whole index.
    try:
        root = directory()
        if root is None:
            return
        root.mkdir(mode=0o700, parents=True, exist_ok=True)
        dest = root / filename
        if dest.suffix == ".path" and dest.is_file() and not dest.is_symlink():
            with dest.open("rb") as saved:
                if saved.read(len(data) + 1) == data:
                    return
        with tempfile.TemporaryDirectory(dir=root) as work:
            staged = Path(work) / "record"
            staged.write_bytes(data)
            staged.replace(dest)
    except OSError:
        pass  # A read-only cache must not break browsing or saving.


def remember_catalog(domain, raw):
    domains.name(domain)
    _write(domain + ".json", raw)


def remember_copy(path):
    absolute = os.fsencode(path.resolve())
    _write(sha256(absolute).hexdigest() + ".path", absolute)


def _copy(data):
    path = Path(os.fsdecode(data))
    if not path.is_absolute() or path.is_symlink():
        return None
    for name in ("ethotype.toml", "predicate.expr", "property.cbor", "definitions.ndjson"):
        item = path / name
        if item.is_symlink() or not item.is_file():
            return None
    text = catalog.read_text(path / catalog.FILE)
    if not text.startswith(bundle.HEADERS):
        return None
    entries, sources = catalog.parse(text)
    if len(entries) != 1 or sources:
        return None
    name, key = next(iter(entries.items()))
    return dict(path=str(path), name=name, cid=key)


def overview():
    """Summarize local metadata without DNS, IPFS, RPC or running Lean."""
    catalogs, fetched = {}, []
    try:
        root = directory()
        files = list(root.iterdir()) if root is not None and root.is_dir() else []
    except OSError:
        files = []
    for item in files:
        try:
            if item.suffix not in (".json", ".path") or item.is_symlink() or not item.is_file():
                continue
            with item.open("rb") as stream:
                raw = stream.read(catalog.LIMIT + 1)
            if len(raw) > catalog.LIMIT:
                continue
            if item.suffix == ".json":
                domains.name(item.stem)
                entries = catalog.validate(json.loads(raw))
                catalogs[item.stem] = dict(source="cached", properties=entries)
            elif item.stem == sha256(raw).hexdigest() and (copy := _copy(raw)):
                fetched.append(copy)
        except (OSError, ValueError, RecursionError):
            continue  # Ignore stale paths and malformed records independently.
    if STARTER not in catalogs:
        # Minimal verifier installations ship without example files.
        entries = catalog.local(SNAPSHOT)[0] if SNAPSHOT.is_file() else {}
        catalogs[STARTER] = dict(source="bundled", properties=entries)
    return dict(catalogs=catalogs, fetched=sorted(fetched, key=lambda x: x["path"]))
