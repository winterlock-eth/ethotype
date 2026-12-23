"""An IPFS catalog is canonical JSON. It names rules, describes them and says where to look for proofs.

The first format is a plain map from names to property CIDs. A catalog that also carries descriptions
or proof indexes uses the second one. Only local TOML remembers update sources.
"""
from dataclasses import dataclass, field
import json
from pathlib import Path
import sys
import tempfile

from . import domains, ipfs
from .content import SLUG, suggestion, validate_name

LIMIT = 32768
LOCAL_LIMIT = 256 * 1024  # Also allow tracked domains and comments in local TOML.
FILE = Path("ethotype.toml")
FORMAT = "pcc-catalog-v1"
# What the publisher says about a rule, in characters. The summary is a question that PASS answers with yes.
# FAIL proves the opposite of the rule, and "fail" says what that means. It must be true each time.
TEXT = {"summary": 160, "fail": 160, "details": 1200}
MAX_INDEXES = 4


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("ascii")


def validate_names(entries):
    if not isinstance(entries, dict) or not entries:
        raise ValueError("Expected a nonempty catalog")
    for label in entries:
        validate_name(label)
    # Every supported property CID is the same width. Measure the exact published
    # JSON size even when authoring, before compiling a single local Lean file.
    if len(canonical(dict.fromkeys(entries, ipfs.cid(b"", ipfs.DAG)))) > LIMIT:
        raise ValueError("Catalog exceeds 32 KiB of canonical JSON")


def validate(entries):
    validate_names(entries)
    for label, key in entries.items():
        if not ipfs.valid(key, ipfs.DAG):
            raise ValueError(f"Invalid property CID for {label}")
    return entries


@dataclass(frozen=True)
class Catalog:
    entries: dict  # Name to property CID.
    notes: dict = field(default_factory=dict)  # Name to the publisher's texts. Nobody verifies them.
    indexes: tuple = ()  # Proof indexes. Hints as well, because Lean checks every proof.

    def __post_init__(self):
        validate(self.entries)
        if not isinstance(self.notes, dict) or not self.notes.keys() <= self.entries.keys():
            raise ValueError("Descriptions must belong to a rule in the catalog")
        for label, note in self.notes.items():
            if not isinstance(note, dict) or not note or not note.keys() <= TEXT.keys():
                raise ValueError(f"Describe {label} with summary, fail and details")
            for name, text in note.items():
                # Line breaks and terminal control characters could imitate other output.
                if not isinstance(text, str) or not text.isprintable() or not 1 <= len(text) <= TEXT[name]:
                    raise ValueError(f"The {name} of {label} must be one line of 1 to {TEXT[name]} printable characters")
        if len(self.indexes) > MAX_INDEXES or not all(map(ipfs.is_index, self.indexes)):
            raise ValueError(f"Expected up to {MAX_INDEXES} proof index CIDs or IPNS names")
        if len(self.raw()) > LIMIT:
            raise ValueError("Catalog exceeds 32 KiB of canonical JSON")

    def raw(self):
        if not self.notes and not self.indexes:
            return canonical(self.entries)
        return canonical({"format": FORMAT, "indexes": list(self.indexes),
                          "properties": {label: {"cid": key, **self.notes.get(label, {})}
                                         for label, key in self.entries.items()}})


def decode(raw):
    obj = json.loads(raw)
    if isinstance(obj, dict) and obj.get("format") == FORMAT:
        rules, indexes = obj.get("properties"), obj.get("indexes")
        if (not isinstance(rules, dict) or not isinstance(indexes, list)
                or not all(isinstance(rule, dict) and "cid" in rule for rule in rules.values())):
            raise ValueError("Expected a canonical Ethotype catalog")
        notes = {label: {k: v for k, v in rule.items() if k != "cid"} for label, rule in rules.items() if len(rule) > 1}
        result = Catalog({label: rule["cid"] for label, rule in rules.items()}, notes, tuple(indexes))
    else:
        result = Catalog(obj)
    if result.raw() != raw:
        raise ValueError("Expected a canonical Ethotype catalog")
    return result


def load(source, rpc, *, browse=False):
    """Read a Catalog. Its descriptions and proof indexes stay available through library."""
    from . import library
    if source is None:
        result = described()
        library.saw(FILE.name, result)
        return result
    key = source if ipfs.valid(source) else domains.resolve(source, rpc, browse=browse)
    raw = ipfs.get(key, LIMIT)
    result = decode(raw)
    library.saw("the catalog" if ipfs.valid(source) else source, result)
    if not ipfs.valid(source):
        library.remember_catalog(source, raw)
    return result


def lookup(ref, rpc, *, browse=False):
    if ipfs.valid(ref) or ipfs.valid(ref, ipfs.DAG):
        return ref
    source, sep, label = ref.partition("/")
    if not sep:
        source, label = None, ref
    if not SLUG.fullmatch(label) or len(label) > 63:
        raise ValueError("Expected a property CID, a local name or a domain/name")
    if source is None and not FILE.exists():
        raise ValueError(f"No {FILE} in this directory. Use DOMAIN/{label} from ethotype list "
                         f"or run ethotype add DOMAIN/{label} to save the short name.")
    entries = load(source, rpc, browse=browse).entries
    if label not in entries:
        raise ValueError(f"No property named {label} in {source or FILE}.{suggestion(label, entries)}")
    key = entries[label]
    if not browse and not sys.stdout.isatty():  # A terminal shows the CID with the result.
        print(f"property {label} {key}", file=sys.stderr)
    return key


def check_local_size(data):
    if len(data) > LOCAL_LIMIT:
        raise ValueError("Local TOML exceeds 256 KiB")


def read_text(path=FILE):
    with path.open("rb") as source:
        data = source.read(LOCAL_LIMIT + 1)
    check_local_size(data)
    return data.decode("utf-8").replace("\r\n", "\n")


def document(text):
    try:
        import tomllib
    except ImportError:
        raise ValueError("Local catalogs need Python 3.11 or later") from None
    obj = tomllib.loads(text)
    obj.pop("model", None)  # Only authors use it. See project.model().
    indexes = obj.pop("indexes", [])
    if set(obj) != {"properties"} or not isinstance(obj["properties"], dict) or not isinstance(indexes, list):
        raise ValueError("Expected a single [properties] table, with an optional list of proof indexes above it")
    validate_names(obj["properties"])
    return obj["properties"], tuple(indexes)


def table(text):
    return document(text)[0]


def extras(path=None):
    """The descriptions and proof indexes in a local file, for any kind of entry."""
    rules, indexes = document(read_text(path or FILE))
    notes = {label: {name: value[name] for name in TEXT if name in value}
             for label, value in rules.items() if isinstance(value, dict)}
    return {label: note for label, note in notes.items() if note}, indexes


def parse(text):
    entries, sources = {}, {}
    for label, value in table(text).items():
        if isinstance(value, dict):
            if "cid" not in value or not value.keys() <= {"cid", "source", *TEXT}:
                raise ValueError(f"Expected cid, and optionally source, summary, fail and details for {label}")
            if "source" in value:
                if not isinstance(value["source"], str):
                    raise ValueError(f"Expected a domain as the source of {label}")
                domains.name(value["source"])
                sources[label] = value["source"]
            value = value["cid"]
        entries[label] = value
    return validate(entries), sources


def local(path=FILE):
    if path == FILE and not path.exists():
        raise ValueError("No ethotype.toml in this directory. Browse with ethotype list DOMAIN, save a choice with "
                         "ethotype add DOMAIN/NAME, or create a project with ethotype init")
    return parse(read_text(path))


def described(path=None):
    path = path or FILE
    return Catalog(local(path)[0], *extras(path))


def edit(domain, label, key, *, update=False):
    """Preserve comments and hand-written entries. Check the entire edit before replacing."""
    domains.name(domain)
    validate({label: key})
    if FILE.is_symlink():
        raise ValueError("Refusing to edit a symlink")
    old = read_text(FILE) if FILE.exists() else None
    entries, sources = parse(old) if old is not None else ({}, {})

    def line(cid):
        return f'{label} = {{ cid = "{cid}", source = "{domain}"'

    if update:
        if sources.get(label) != domain:
            raise ValueError(f"No tracked property {domain}/{label}")
        original = line(entries[label])
        # A description may follow the source on the same line.
        text = "\n".join(line(key) + row[len(original):] if row.startswith(original) else row for row in old.split("\n"))
    else:
        if label in entries:
            raise ValueError(f"{label} already exists in {FILE}")
        text = (old or "[properties]").rstrip("\n") + "\n" + line(key) + " }\n"
    entries[label], sources[label] = key, domain
    data = text.encode("utf-8")
    check_local_size(data)
    if parse(text) != (entries, sources):
        raise ValueError(f"Cannot safely edit {FILE}. Update the CID manually")
    with tempfile.NamedTemporaryFile(dir=FILE.parent, delete=False) as tmp:
        tmp.write(data)
    staged = Path(tmp.name)
    try:
        if old is not None:
            staged.chmod(FILE.stat().st_mode & 0o777)
        if (read_text(FILE) if FILE.exists() else None) != old:
            raise ValueError(f"{FILE} changed during edit")
        staged.replace(FILE)
    finally:
        staged.unlink(missing_ok=True)
