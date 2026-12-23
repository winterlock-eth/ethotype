"""Presentation of public observations. No text here participates in verification."""
from hashlib import sha256
import shlex
import sys

from . import __version__, identity, inputs

# These captions are part of the installed documentation. A domain can reassign
# a name, so only an exact match to the reviewed expression may select a guide.
GUIDES = {
    "bafyreid4tb5quskz6k42hsodn6loms2evh6zqxws3uwikwyo34dwthf42e": (
        "Does a payment require both phone and laptop approval?",
        "The administrator must neither bypass nor veto the pair. Three flags represent "
        "authenticated approvals. The model covers two compiled policy layouts only. "
        "A refutation alone cannot distinguish an unsupported layout from a policy violation.",
    ),
    "bafyreic747h3bqm26rrealdkcn2ioe3bqtqx7cflwf7qxm6qj2sywfv6q4": (
        "Can the owner switch implementations within 48 hours if the vendor disappears?",
        "The owner changes the implementation pointer in storage slot 1 and keeps the controller address. "
        "A second call may be needed. The 48-hour limit covers contract delay, assuming chain time advances, "
        "enough gas and transaction inclusion. Execution through the pointer is outside this rule. "
        "Outsider calls must leave state unchanged "
        "and each call must preserve the bound on the stored time. "
        "172800#256 means 172,800 seconds encoded as a 256-bit word.",
    ),
    "bafyreignlfvc44wskllxtprxwk2qibwmz5nmu4jpmmeeo6u7heck4cklay": (
        "Does this Ethereum mainnet Safe proxy point to the expected implementation?",
        "Checks chain ID 1, exact SafeProxy 1.4.1 bytes and the low 160 bits of storage slot 0 "
        "against a nonzero implementation address you supply independently. "
        "Owners, modules and implementation behavior are outside this property.",
    ),
}


def progress(message):
    sys.stderr.write(message + "\n")
    sys.stderr.flush()


def version():
    base = identity.ROOT
    pin = (base / "lean/lean-toolchain").read_text().strip()
    digest = sha256()
    for path in ("cli.py", "lean/modules.py", "verifier.py", "lean/check", "lean/Verify.lean",
                 "lean/PccCodec.lean", "lean/Predicate.lean", "predicate.py", "inputs.py", *identity.SOURCES):
        digest.update(sha256((base / path).read_bytes()).digest())
    return f"Ethotype {__version__} (checker {digest.hexdigest()[:12]}, {pin})"


def overview(key, rule, ref):
    lines = []
    if key in GUIDES:
        question, scope = GUIDES[key]
        lines.extend([question, f"Scope (CLI guide)  {scope}"])
    names = inputs.names(rule)
    paths, scalars = inputs.split(names)
    if names:
        lines.append("Arguments    runtime, " + ", ".join(names))
    deployed = paths or any(not name.startswith("wallet:") for name in scalars)
    target = "ADDRESS" if deployed else "--runtime runtime.hex"
    flags = "".join(f" --input {name[7:]}=VALUE" for name in scalars if name.startswith("wallet:"))
    lines.append(f"Check        ethotype check {ref} {target}{flags}")
    if deployed:
        lines.append("             Set ETH_RPC_URL for deployed code and state.")
    else:
        lines.append("             Supply your own deployed bytecode as runtime.hex.")
    lines.append("             Ethotype looks for proofs on IPFS. A saved property contains only the rule.")
    return "\n".join(lines)


def observations(prop, snapshot, row, names):
    _, scalars = inputs.split(names)
    record = dict(property=prop, runtime_sha256=sha256(snapshot.code).hexdigest(),
                  inputs={name: hex(value) for name, value in zip(scalars, row, strict=True)},
                  checker=version())
    if snapshot.block_hash:
        record.update(block=snapshot.block, block_hash=snapshot.block_hash)
    return record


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
