"""Reviewed Lean models. Only the local installation defines these bindings."""
from dataclasses import dataclass
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ethotype import inputs

MAX_EXPR = 1 << 18


@dataclass(frozen=True)
class Model:
    module: str
    directory: str
    # In decompression order: block name, CID, exact uncompressed length.
    parts: tuple[tuple[str, str, int], ...]


BYTECODE = Model("Bytecode", "bytecode", (
    ("model", "bafkreigpnpt3rknao5nsh7obvhy6hsylzg7lhi76cabfg5jefgfq7e5shm", 371317),
))
EXIT = Model("ExitModel", "exit", (
    ("model", "bafkreiexek4nvu2bhmmtgejgp2pdnz27m45fdb4kyw3dn2v7synqamjmee", 1255301),
    ("tail", "bafkreiaoyqkyuc7udk4ud4qrsle4etnnigq73gnbd7yixwj6ibt3khgntm", 42807),
))
INSTALLED = (BYTECODE, EXIT)


def select(data: bytes) -> Model:
    """The extension declares its constants in Exit. Lean enforces the selection."""
    if len(data) > MAX_EXPR:
        raise ValueError("Invalid portable Lean predicate")
    inputs.names(data)
    # Only constant and projection rows can name declarations. A missing
    # dependency fails kernel checking, with no retry in a larger environment.
    for row in data.split(b"\n"):
        if row.startswith((b"c Exit.", b"j Exit.")):
            return EXIT
    return BYTECODE


if __name__ == "__main__":
    with open(sys.argv[1], "rb") as source:
        print(select(source.read(MAX_EXPR + 1)).module)
