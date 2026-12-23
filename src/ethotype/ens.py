"""Read an ENS contenthash through the Universal Resolver. Never follow offchain redirects."""
import re

UNIVERSAL = "0xeEeEEEeE14D718C2B47D9923Deab1335E144EeEe"
RESOLVE = bytes.fromhex("9061b923")  # resolve(bytes,bytes)
CONTENTHASH = bytes.fromhex("bc1c58d1")  # contenthash(bytes32)
WORD = 32
MASK = (1 << 64) - 1
ROUNDS = (0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
          0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
          0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
          0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
          0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
          0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008)


def _rotate(value, count):
    return (value << count | value >> 64 - count) & MASK if count else value


def keccak256(data):
    """Ethereum's hash. Python's sha3_256 pads differently."""
    rate = 136
    data += b"\x01" + bytes(-(len(data) + 1) % rate)
    data = data[:-1] + bytes([data[-1] | 0x80])
    a = [0] * 25
    for start in range(0, len(data), rate):
        for i in range(rate // 8):
            a[i] ^= int.from_bytes(data[start + 8 * i:start + 8 * i + 8], "little")
        for constant in ROUNDS:
            c = [a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20] for x in range(5)]
            a = [a[i] ^ c[(i - 1) % 5] ^ _rotate(c[(i + 1) % 5], 1) for i in range(25)]
            b, x, y = [a[0]] + [0] * 24, 1, 0
            for t in range(24):
                target = y + 5 * ((2 * x + 3 * y) % 5)
                b[target] = _rotate(a[x + 5 * y], (t + 1) * (t + 2) // 2 % 64)
                x, y = y, (2 * x + 3 * y) % 5
            a = [b[i] ^ ~b[i - i % 5 + (i + 1) % 5] & MASK & b[i - i % 5 + (i + 2) % 5] for i in range(25)]
            a[0] ^= constant
    return b"".join(lane.to_bytes(8, "little") for lane in a[:4])


def namehash(name):
    node = bytes(WORD)
    for label in reversed(name.split(".")):
        node = keccak256(node + keccak256(label.encode("ascii")))
    return node


def _number(value):
    return value.to_bytes(WORD, "big")


def _packed(data):
    return _number(len(data)) + data + bytes(-len(data) % WORD)


def _bytes(data, position):
    """The dynamic bytes value whose offset is stored at this position."""
    offset = int.from_bytes(data[position:position + WORD], "big")
    size = int.from_bytes(data[offset:offset + WORD], "big")
    value = data[offset + WORD:offset + WORD + size]
    if len(data) < position + WORD or len(data) < offset + WORD or len(value) != size:
        raise ValueError("Invalid ENS response")
    return value


def request(name):
    wire = b"".join(bytes([len(s)]) + s.encode("ascii") for s in name.split(".")) + b"\0"
    first = _packed(wire)
    data = RESOLVE + _number(2 * WORD) + _number(2 * WORD + len(first)) + first + _packed(CONTENTHASH + namehash(name))
    return {"to": UNIVERSAL, "data": "0x" + data.hex()}


def contenthash(name, call):
    """Ask through call(params), an eth_call. Empty bytes mean that no record is set."""
    raw = call([request(name), "latest"])
    if not re.fullmatch(r"0x(?:[0-9a-fA-F]{2})+", raw):
        raise ValueError("Invalid ENS response")
    data = bytes.fromhex(raw[2:])
    answer = _bytes(data, 0)
    if not int.from_bytes(data[WORD:2 * WORD], "big"):
        raise ValueError(f"No ENS resolver for {name}")
    return _bytes(answer, 0)
