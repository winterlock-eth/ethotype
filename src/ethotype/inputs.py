"""Ordered, CID-bound sources for runtime bytes and uint256 observations."""
import re

from .content import validate_name

MAX_INPUTS = 8
_MAX_HEADER = len("predicate-v1") + MAX_INPUTS * (6 + 79 * MAX_INPUTS)


def _decimal(text):
    if not re.fullmatch(r"0|[1-9][0-9]{0,77}", text) or int(text) >= 2**256:
        raise ValueError("Expected an unsigned 256-bit decimal integer")
    return int(text)


def header(names) -> bytes:
    """Encode the first line without a newline. Order determines argument order."""
    if not isinstance(names, (tuple, list)) or len(names) > MAX_INPUTS:
        raise ValueError("Expected a list of at most eight input sources")
    for index, name in enumerate(names):
        if not isinstance(name, str):
            raise ValueError("Expected a string input source")
        if name.startswith("code:"):
            if index and not names[index-1].startswith("code:"):
                raise ValueError("Declare code inputs before scalar values")
            path = name.removeprefix("code:")
            if "/" in path and name.rsplit("/", 1)[0] not in names[:index]:
                raise ValueError("Declare the parent code path first")
            _decimal(path.split("/")[-1])
        elif name.startswith("storage:"):
            _decimal(name.removeprefix("storage:"))
        elif name.startswith("wallet:"):
            validate_name(name.removeprefix("wallet:"))
        elif name not in ("address", "chainid"):
            raise ValueError("Expected code:SLOT, storage:SLOT, wallet:NAME, address or chainid")
    if len(set(names)) != len(names):
        raise ValueError("Duplicate input source")
    return " ".join(("predicate-v1", *names)).encode("ascii")


def names(table: bytes) -> tuple[str, ...]:
    """Parse only the canonical header. Lean checks the expression rows."""
    end = table.find(b"\n", 0, _MAX_HEADER + 1)
    if end < 0:
        raise ValueError("Missing or oversized predicate header")
    line = table[:end]
    sources = tuple(line.decode("ascii").split(" ")[1:])
    if header(sources) != line:
        raise ValueError("Invalid predicate header")
    return sources


def split(sources):
    """Code paths form a prefix. Each expands to two Nat arguments."""
    n = sum(name.startswith("code:") for name in sources)
    return tuple(name[5:] for name in sources[:n]), sources[n:]


def uint256(text):
    if re.fullmatch(r"0x[0-9a-fA-F]{1,64}", text):
        return int(text, 16)
    return _decimal(text)


def wallet_values(items: list[str]) -> dict[str, int]:
    """Parse local --input NAME=VALUE flags. Hex permits leading zeroes."""
    wallet = {}
    for item in items:
        label, sep, text = item.partition("=")
        validate_name(label)
        if not sep or label in wallet:
            raise ValueError("Supply each --input NAME=VALUE exactly once")
        wallet[label] = uint256(text)
    return wallet


def collect(names, wallet, observe) -> tuple[int, ...]:
    """Validate all local arguments before reading any chain observations."""
    header(names)
    local = {}
    for source in names:
        if source.startswith("wallet:"):
            label = source.removeprefix("wallet:")
            value = wallet.get(label) if wallet is not None else None
            if type(value) is not int or not 0 <= value < 2**256:
                raise ValueError(f"Expected --input {label}=VALUE (unsigned 256-bit integer)")
            local[source] = value
    return tuple(local[name] if name in local else observe(name) for name in names)
