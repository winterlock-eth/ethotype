"""Offline hints from catalogs: names, descriptions and proof indexes. Never use them to resolve a property."""
from hashlib import sha256
import json
import os
from pathlib import Path

from . import bundle, cache, catalog, domains

STARTER = "winterlock.app"
SNAPSHOT = Path(__file__).with_name("winterlock.toml")


_seen = {}  # Catalogs that this command has read.


def saw(source, catalog):
    _seen[source] = catalog


def about(key):
    """Who describes this rule, and how. The words come from a catalog and nobody verifies them."""
    for source, known in (*reversed(_seen.items()), *_remembered().items()):
        for label, note in known.notes.items():
            if known.entries[label] == key:
                return source, note
    return None, {}


def indexes():
    """Proof indexes from the catalogs read by this command, then the installed and remembered ones."""
    return tuple(tuple(index for known in group for index in known.indexes)
                 for group in (reversed(_seen.values()), (*_starter(), *_remembered().values())))


def directory():
    return cache.directory("library")


def _write(filename, data):
    try:
        root = directory()
        if root is None:
            return
        dest = root / filename
        if dest.suffix == ".path" and dest.is_file() and not dest.is_symlink():
            with dest.open("rb") as saved:
                if saved.read(len(data) + 1) == data:
                    return
        cache.write(root, filename, data)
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


def _records():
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
                yield item, catalog.decode(raw)
            elif item.stem == sha256(raw).hexdigest() and (copy := _copy(raw)):
                yield item, copy
        except (OSError, ValueError, TypeError, RecursionError):
            continue  # Ignore stale paths and malformed records independently.


def _remembered():
    """The last seen version of each catalog."""
    return {item.stem: record for item, record in sorted(_records(), key=lambda pair: pair[0])
            if isinstance(record, catalog.Catalog)}


def _starter():
    """The catalog that comes with the installation. Its proof indexes work before any catalog was read."""
    # Minimal verifier installations ship without example files.
    return [catalog.described(SNAPSHOT)] if SNAPSHOT.is_file() else []


def overview():
    """Summarize local metadata without DNS, IPFS, RPC or running Lean."""
    records = list(_records())
    catalogs = {item.stem: dict(source="cached", properties=record.entries)
                for item, record in records if isinstance(record, catalog.Catalog)}
    if STARTER not in catalogs:
        entries = {label: key for known in _starter() for label, key in known.entries.items()}
        catalogs[STARTER] = dict(source="bundled", properties=entries)
    return dict(catalogs=catalogs, fetched=sorted((record for _, record in records if isinstance(record, dict)),
                                                  key=lambda x: x["path"]))
