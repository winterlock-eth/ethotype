"""A movable, single-property copy. Only the installed checker interprets predicates."""
from contextlib import ExitStack
from hashlib import sha256
from pathlib import Path
import zlib

from . import catalog, identity, models
from .content import DAG, cid

HEADER = "# Saved by ethotype fetch\n"
HEADERS = (HEADER, "# Saved by pcc fetch\n")  # The preview wrote the second one.
# Digests of the reviewed, decompressed exports. A minimal wallet has no
# compressed blocks, and recompression can differ between zlib versions.
EXPORTS = {
    models.BYTECODE: "4ae97b0887e1cc18af7a5f758980edc30b1e1f89ce060814e51b14b8a306ab06",
    models.EXIT: "03c35fba35f614bad68add6545f51c737c97a1f8e1ee8b9a41750792d6867ca6",
}


def saved(path=Path(".")):
    manifest = path / catalog.FILE
    return manifest.is_file() and catalog.read_text(manifest).startswith(HEADERS)


def _file(path, limit):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"Expected a regular file at {path}")
    with path.open("rb") as source:
        data = source.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"Oversized {path}")
    return data


def _check_export(model, data):
    if model.blocks:
        if data != b"".join(map(models.unpack, model.blocks)):
            raise ValueError("definitions.ndjson differs from the model of this rule")
        return data
    if sha256(data).hexdigest() != EXPORTS[model]:
        raise ValueError(f"definitions.ndjson differs from the reviewed {model.module} model")
    return data


def _export(path, model):
    size = sum(size for _, _, size in model.parts)
    return _check_export(model, _file(path / "definitions.ndjson", size))


def definitions(rule):
    """Read an offline export from a saved copy or a full author installation."""
    identity.check_installation()
    model = models.select(rule)
    if model.blocks:
        return b"".join(map(models.unpack, model.blocks))
    if saved():
        return _export(Path("."), model)
    parts = []
    for name, key, _ in model.parts:
        path = identity.ROOT / "lean" / model.directory / f"{name}.zlib"
        block = path.read_bytes()
        if cid(block) != key:
            raise ValueError(f"Incorrect installed model at {path}")
        parts.append(zlib.decompress(block))
    return _check_export(model, b"".join(parts))


def _descriptor(key, rule):
    identity.check_installation()
    data = identity.predicate(rule)
    if cid(data, DAG) != key:
        raise ValueError("predicate.expr and its model do not match the property CID")
    return data


def read(path=Path(".")):
    """Return local terms like project.read(), or None for an ordinary catalog."""
    if not saved(path):
        return None
    manifest = path / catalog.FILE
    if manifest.is_symlink():
        raise ValueError(f"Expected a regular file at {manifest}")
    entries, sources = catalog.local(manifest)
    if len(entries) != 1 or sources:
        raise ValueError("A saved copy needs one fixed property CID in ethotype.toml")
    (name, key), = entries.items()
    rule = _file(path / "predicate.expr", models.MAX_EXPR)
    # Decompression can't be undone reliably. So a copy also keeps the blocks that the CID covers.
    blocks = [_file(path / f"{part}.zlib", 1 << 20) for part in ("model", "tail") if (path / f"{part}.zlib").exists()]
    if blocks:
        rule = models.pin(rule, blocks)
    descriptor = _descriptor(key, rule)
    if _file(path / "property.cbor", len(descriptor)) != descriptor:
        raise ValueError("property.cbor does not match the property CID")
    _export(path, models.select(rule))
    # statement.txt is a convenience rendering. Always inspect the checked term.
    return {name: rule}


def save(path, name, key, rule, statement, definitions_data=None):
    """Write a new directory only after checking all data. The caller renders Lean."""
    catalog.validate({name: key})
    descriptor = _descriptor(key, rule)
    export = (definitions(rule) if definitions_data is None
              else _check_export(models.select(rule), definitions_data))
    files = {
        "property.cbor": descriptor,
        "predicate.expr": rule,
        "definitions.ndjson": export,
        "statement.txt": (statement.rstrip() + "\n").encode(),
        "ethotype.toml": f'{HEADER}[properties]\n{name} = "{key}"\n'.encode(),
    }
    model = models.select(rule)
    files.update({f"{part}.zlib": block for (part, _, _), block in zip(model.parts, model.blocks)})
    # Exclusive creation also protects an empty directory or dangling symlink.
    # Roll back only our own files. Write the catalog last.
    try:
        path.mkdir(mode=0o700)
    except FileExistsError:
        raise ValueError(f"Refusing to overwrite {path}. Choose a new directory with --out DIR") from None
    with ExitStack() as cleanup:
        cleanup.callback(path.rmdir)
        for filename, data in files.items():
            target = path / filename
            with target.open("xb") as out:
                cleanup.callback(target.unlink)
                out.write(data)
        cleanup.pop_all()
