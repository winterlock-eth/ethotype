"""Offline EIP-1186 checks for the example. The root comes from the wallet."""
from dataclasses import dataclass
import re

from eth_hash.auto import keccak
import rlp
from trie import HexaryTrie

EMPTY_TRIE = keccak(rlp.encode(b""))
EMPTY_CODE = keccak(b"")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def data(text, size=None, limit=24576):
    require(isinstance(text, str) and len(text) <= 2 + 2 * limit
            and re.fullmatch("0x(?:[a-fA-F0-9]{2})*", text), "Invalid hex data")
    raw = bytes.fromhex(text[2:])
    require(size is None or len(raw) == size, "Unexpected byte length")
    return raw


def quantity(text):
    require(isinstance(text, str) and re.fullmatch("0x(?:0|[1-9a-fA-F][0-9a-fA-F]{0,63})", text),
            "Invalid RPC quantity")
    return int(text, 16)


def word(value):
    return value.to_bytes(32, "big")


def lookup(root, key, proof):
    # Both address and storage paths in Ethereum use Keccak-hashed keys.
    require(type(root) is bytes and len(root) == 32, "Expected a trusted root")
    require(isinstance(proof, list) and len(proof) <= 65, "Invalid trie proof")
    try:
        nodes = [rlp.decode(data(node, limit=1024)) for node in proof]
        return HexaryTrie.get_from_proof(root, keccak(key), nodes)
    except Exception as err:
        # The trie and RLP libraries raise several different decoding errors.
        raise ValueError("Invalid trie proof for the wallet root") from err


@dataclass(frozen=True)
class Account:
    code: bytes
    nonce: int
    storage_root: bytes
    slots: tuple[int, ...]


def verify(root, address, evidence, slots):
    """Authenticate code and each requested slot, including proofs of absence."""
    proof = evidence["proof"]
    require(data(proof["address"], 20) == address, "Account address mismatch")
    leaf = lookup(root, address, proof["accountProof"])
    nonce, balance = quantity(proof["nonce"]), quantity(proof["balance"])
    storage, code_hash = data(proof["storageHash"], 32), data(proof["codeHash"], 32)
    if leaf:
        require(leaf == rlp.encode([nonce, balance, storage, code_hash]), "Account fields differ from proof")
    else:
        require((nonce, balance, storage, code_hash) == (0, 0, EMPTY_TRIE, EMPTY_CODE),
                "Unexpected data for an absent account")
    code = data(evidence["code"])
    require(keccak(code) == code_hash, "Code differs from authenticated code hash")
    rows = proof["storageProof"]
    require(isinstance(rows, list) and len(rows) == len(slots), "Missing or extra storage proofs")
    values = {}
    for row in rows:
        key = data(row["key"], 32)
        slot = int.from_bytes(key, "big")
        require(slot in slots and slot not in values, "Unexpected or duplicate storage slot")
        raw = lookup(storage, key, row["proof"])
        value = quantity(row["value"])
        require(raw == (rlp.encode(value) if value else b""), "Storage value differs from proof")
        values[slot] = value
    return Account(code, nonce, storage, tuple(values[i] for i in slots))
