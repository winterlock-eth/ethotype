"""Presentation of public observations. No text here participates in verification."""
from hashlib import sha256
import shlex
import sys

from . import __version__, ethereum, identity, inputs


def progress(message):
    sys.stderr.write(message + "\n")
    sys.stderr.flush()


def version():
    base = identity.ROOT
    pin = (base / "lean/lean-toolchain").read_text().strip()
    digest = sha256()
    for path in ("cli.py", "lean/modules.py", "verifier.py", "lean/check", "lean/Verify.lean",
                 "lean/PccCodec.lean", "lean/PccModel.lean", "lean/Predicate.lean", "models.py", "predicate.py", "inputs.py", *identity.SOURCES):
        digest.update(sha256((base / path).read_bytes()).digest())
    return f"Ethotype {__version__} (checker {digest.hexdigest()[:12]}, {pin})"


def overview(rule, ref, source=None, note=None):
    """Start with what the catalog called source says about the rule, if anything."""
    lines = []
    if note:
        lines += [note[part] for part in ("summary", "details") if part in note]
        lines += [f"This description comes from {source}. The Lean below is the exact rule.", ""]
    names = inputs.names(rule)
    paths, scalars = inputs.split(names)
    if names:
        lines.append("Arguments    runtime, " + ", ".join(names))
    deployed = paths or any(not name.startswith("wallet:") for name in scalars)
    target = "ADDRESS" if deployed else "TARGET"
    flags = "".join(f" --input {name[7:]}=VALUE" for name in scalars if name.startswith("wallet:"))
    lines.append(f"Check        ethotype check {ref} {target}{flags}")
    if deployed:
        lines.append("             Ethotype asks a public Ethereum service, or yours if ETH_RPC_URL is set.")
    else:
        lines.append("             TARGET is a contract address or a file with runtime bytecode.")
    return "\n".join(lines)


def answer(record, ref, source=None, note=None):
    """The verdict for people. Scripts get one line or JSON instead."""
    note, verdict = note or {}, record["verdict"]
    if verdict == "UNKNOWN":
        text = record["reason"]
    elif verdict == "PASS":
        text = "Yes." if "summary" in note else "The rule holds."
    else:
        text = note.get("fail", "The rule does not hold.")
    if "summary" in note:
        print(f"\n{note['summary']}  ({source})")
    print(f"\n{verdict}  {text}\n")
    if verdict != "UNKNOWN":
        print("This is proved for exactly this bytecode.")
    rows = {"Rule": f"{ref}  {record['property']}" if ref != record["property"] else ref, "Target": record["target"],
            **record["inputs"], "Block": record.get("block"), "Ethereum": record.get("rpc"), "Code": f"sha256 {record['runtime_sha256']}",
            "Proof": record.get("proof")}
    for name, value in rows.items():
        if value is not None:
            print(f"{name:<9}  {value}")


def observations(prop, snapshot, row, names):
    _, scalars = inputs.split(names)
    record = dict(property=prop, runtime_sha256=sha256(snapshot.code).hexdigest(),
                  inputs={name: hex(value) for name, value in zip(scalars, row, strict=True)},
                  checker=version())
    if snapshot.block_hash:
        record.update(block=snapshot.block, block_hash=snapshot.block_hash)
        if host := ethereum.service():
            record.update(rpc=host)
    return record


def listing(catalog, source):
    """Print usable names. Descriptions only go to people, so that scripts can split each line."""
    prefix = f"{source}/" if source else ""
    width = max(map(len, catalog.entries))
    for label, key in sorted(catalog.entries.items()):
        print(f"{prefix}{label:<{width}}  {key}")
        if sys.stdout.isatty() and "summary" in catalog.notes.get(label, {}):
            print("  " + catalog.notes[label]["summary"])
    if source is None:
        print("\nUse ethotype list --all for known catalogs and fetched copies.")


def library_overview(data):
    if data["fetched"]:
        print("Fetched copies")
        for item in data["fetched"]:
            path = item["path"]
            if path.isprintable():
                print(f"  cd {shlex.quote(path)} && ethotype show {item['name']}")
            else:
                print(f"  {item['name']}  {ascii(path)}")
        print()
    print("Known catalogs  ·  offline view")
    for domain, snapshot in sorted(data["catalogs"].items()):
        print(f"  {domain}  ({snapshot['source']})")
        for label in sorted(snapshot["properties"]):
            print(f"    {domain}/{label}")
    print("\nRefresh a catalog with ethotype list DOMAIN. Read a rule with ethotype show DOMAIN/NAME.")
