"""Canonical IDs and catalog labels, independent of transport."""
from base64 import b32decode, b32encode
from difflib import get_close_matches
from hashlib import sha256
import re

SLUG = re.compile(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*")
RAW = "raw"
DAG = "dag-cbor"
PB = "dag-pb"
# CIDv1, content codec, SHA2-256, 32 bytes.
PREFIX = {RAW: b"\x01\x55\x12\x20", DAG: b"\x01\x71\x12\x20", PB: b"\x01\x70\x12\x20"}


def cid(data: bytes, codec=RAW) -> str:
    return "b" + b32encode(PREFIX[codec] + sha256(data).digest()).decode().lower().rstrip("=")


def valid(value: str, codec=RAW) -> bool:
    if not isinstance(value, str) or not re.fullmatch("b[a-z2-7]{58}", value):
        return False
    data = b32decode(value[1:].upper() + "======")
    return data.startswith(PREFIX[codec]) and b32encode(data).decode().lower().rstrip("=") == value[1:]


def suggestion(name, known):
    """Point out a likely typing mistake."""
    close = get_close_matches(name, known, 1)
    return f" Did you mean {close[0]}?" if close else ""


def validate_name(label):
    if (not isinstance(label, str) or len(label) > 63 or not SLUG.fullmatch(label)
            or valid(label) or valid(label, DAG)):
        raise ValueError("Invalid property name. Use lowercase names like size-limit")
