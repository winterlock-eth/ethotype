"""Stage the exact inputs shared by model selection, hashing and Lean."""
from hashlib import sha256
from pathlib import Path
import re
import sys

MAX_RUNTIME = 24576


def _read(source: Path, limit: int) -> bytes:
    with source.open("rb") as stream:
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise ValueError(f"{source.name} too large")
    return raw


def read_runtime(path: Path) -> bytes:
    raw = _read(path, MAX_RUNTIME * 2 + 4)  # optional 0x and CRLF
    digits = raw.strip().removeprefix(b"0x")
    if len(digits) > MAX_RUNTIME * 2 or not re.fullmatch(rb"(?:[a-fA-F0-9]{2})+", digits):
        raise ValueError(f"expected 1–{MAX_RUNTIME} bytes of runtime hex")
    return bytes.fromhex(digits.decode("ascii"))


def prepare(work: Path, predicate: Path, runtime=None) -> str:
    # Select the installed model and check the term from the same private copy.
    with (work / "predicate.expr").open("xb") as stream:
        stream.write(_read(predicate, 262144))
    if runtime is None:
        return ""
    code = read_runtime(runtime)
    with (work / "runtime.hex").open("xb") as stream:
        stream.write(code.hex().encode("ascii"))
    return sha256(code).hexdigest()


if __name__ == "__main__":
    try:
        print(prepare(*map(Path, sys.argv[1:])))
    except (OSError, ValueError) as error:
        sys.exit(str(error))
