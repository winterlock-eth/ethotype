"""Small EVM programs for an isolated recovery exercise. No deployment RPCs."""
from eth_hash.auto import keccak

# Calldata = salt (32 bytes) || init code. Copy the init code into memory
# and call CREATE2 with zero value, then return its result as one word.
# The factory has no post-deployment calls or external dependencies.
FACTORY = bytes.fromhex("5f35 60203603 8060205f37 5f5ff5 5f5260205ff3")

# Five calldata words: recipient, amount, v, r, s. Empty input allows deposits.
# The only two JUMPDESTs before the body are REVERT at 12 and STOP at 16.
PREFIX = bytes.fromhex("""
    36 60a0 14 6012 57
    36 15 6010 57
    5b 5f5f fd
    5b 00
    5b
    30 5f52 6019 600a53
    46 602052 600254 604052
    60405f606037 6096600a20 5f52
    60606040602037
    6020 60a0 6080 5f 6001 5a fa
    15 600c57
    60a051 80 15 600c57
""")
# Memory [10,160) is 0x1900 || ADDRESS || CHAINID || SLOAD(2) ||
# recipient word || amount word. STATICCALL to ecrecover writes at 160,
# initially zero even if invalid input produces no return data.
SINGLE = bytes.fromhex("5f5414")                  # recovered == slot 0
SHARED = bytes.fromhex("805f5414 90 60015414 17")  # ... or slot 1

# Reject a failed guard. Increment slot 2 before the CALL, reject overflow.
# Empty-data CALL to the signed recipient with the signed amount. A failed
# CALL reverts the increment. Slots 0 and 1 are never written by the runtime.
SUFFIX = bytes.fromhex("""
    15 600c57
    600254 600101 80 600255 15 600c57
    5f5f5f5f 602035 5f35 5a f1 15 600c57 00
""")
SOLE_CODE = PREFIX + SINGLE + SUFFIX
SHARED_CODE = PREFIX + SHARED + SUFFIX


def creation(runtime, owner, secondary):
    """Fixed straight-line constructor. No initializer, branches or calls."""
    # PUSH20 owner PUSH0 SSTORE, PUSH20 secondary PUSH1 1 SSTORE.
    stores = b"\x73" + owner + b"\x5f\x55\x73" + secondary + b"\x60\x01\x55"
    # PUSH1 length DUP1 PUSH1 56 PUSH0 CODECOPY PUSH0 RETURN.
    return stores + bytes([0x60, len(runtime)]) + bytes.fromhex("8060385f395ff3") + runtime


def predict(factory, salt, init):
    if len(factory) != 20 or len(salt) != 32:
        raise ValueError("Expected a factory address and a 32-byte salt")
    return keccak(b"\xff" + factory + salt + keccak(init))[-20:]
