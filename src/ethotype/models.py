"""The Lean definitions behind a rule. The CID of a rule covers them, so they are part of its meaning.

Two models are compiled with the installation. Rules can also pin any other one, which then travels
with the rule as data. The checker treats both alike. The installed ones only save time.
"""
from dataclasses import dataclass, field
import zlib
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ethotype import inputs
from ethotype.content import cid

MAX_EXPR = 1 << 18
MAX_DEFINITIONS = 1 << 24
NAMES = (("model",), ("model", "tail"))  # The blocks of a model, in decompression order.


@dataclass(frozen=True)
class Model:
    module: str
    directory: str
    # In decompression order: block name, CID, exact uncompressed length.
    parts: tuple[tuple[str, str, int], ...]
    # The compressed blocks themselves, unless the model is installed.
    blocks: tuple[bytes, ...] = field(default=(), compare=False, repr=False)


BYTECODE = Model("Bytecode", "bytecode", (
    ("model", "bafkreigpnpt3rknao5nsh7obvhy6hsylzg7lhi76cabfg5jefgfq7e5shm", 371317),
))
EXIT = Model("ExitModel", "exit", (
    ("model", "bafkreiexek4nvu2bhmmtgejgp2pdnz27m45fdb4kyw3dn2v7synqamjmee", 1255301),
    ("tail", "bafkreiaoyqkyuc7udk4ud4qrsle4etnnigq73gnbd7yixwj6ibt3khgntm", 42807),
))
INSTALLED = (BYTECODE, EXIT)


class Rule(bytes):
    """A predicate table that brings its own model. Plain bytes use an installed one."""
    model: Model


def unpack(block, limit=MAX_DEFINITIONS):
    stream = zlib.decompressobj()
    data = stream.decompress(block, limit + 1)
    if not stream.eof or stream.unused_data or not 0 < len(data) <= limit:
        raise ValueError("Invalid or oversized Lean definitions")
    return data


def pin(data, blocks):
    """Bind a predicate table to the model in these compressed blocks. The CIDs follow from the blocks."""
    names = next((names for names in NAMES if len(names) == len(blocks)), None)
    if names is None:
        raise ValueError("Expected one or two blocks of Lean definitions")
    parts = tuple((name, cid(block), len(unpack(block))) for name, block in zip(names, blocks, strict=True))
    if sum(size for _, _, size in parts) > MAX_DEFINITIONS:
        raise ValueError("Oversized Lean definitions")
    if any(parts == model.parts for model in INSTALLED):
        return bytes(data)
    rule = Rule(data)
    rule.model = Model("", "", parts, tuple(blocks))
    return rule


def stage(rule, work):
    """Arguments that hand the rule's own model to lean/check. None are needed for an installed one."""
    model = select(rule)
    if not model.blocks:
        return []
    path = work / "definitions.ndjson"
    path.write_bytes(b"".join(map(unpack, model.blocks)))
    return ["--model", path]


def select(data: bytes) -> Model:
    """The extension declares its constants in Exit. Lean enforces the selection."""
    if len(data) > MAX_EXPR:
        raise ValueError("Invalid portable Lean predicate")
    inputs.names(data)
    if isinstance(data, Rule):
        return data.model
    # Only constant and projection rows can name declarations. A missing
    # dependency fails kernel checking, with no retry in a larger environment.
    for row in data.split(b"\n"):
        if row.startswith((b"c Exit.", b"j Exit.")):
            return EXIT
    return BYTECODE


if __name__ == "__main__":
    with open(sys.argv[1], "rb") as source:
        print(select(source.read(MAX_EXPR + 1)).module)
