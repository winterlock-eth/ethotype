"""Wallet side of the exercise. No RPC, source compilation or discovery here."""
from dataclasses import dataclass

from ethotype import predicate
from .account import FACTORY, creation, predict
from .state import EMPTY_TRIE, data, require, verify

# Chosen by the wallet, before consulting a directory, developer or RPC.
PROPERTY = "bafyreiernlwperrsviwspqx5cbnewhbohtomvsauakdiuwkxwgakqsorvu"


@dataclass(frozen=True)
class Subject:
    runtime: bytes
    primary: int
    secondary: int


def authenticate(root, address, evidence, *, factory=None):
    """Derive the inputs to the SAME Lean property in both lifecycle phases."""
    require(type(address) is bytes and len(address) == 20 and int.from_bytes(address, "big") > 0xffff,
            "Expected an ordinary contract address")
    if factory is None:
        live = verify(root, address, evidence["account"], (0, 1))
        require(live.code, "No deployed account")
        return Subject(live.code, *live.slots)

    # Factory and candidate must be authenticated at the same state root.
    require(type(factory) is bytes and len(factory) == 20 and int.from_bytes(factory, "big") > 0xffff,
            "Expected an ordinary factory address")
    maker = verify(root, factory, evidence["factory"], ())
    require(maker.code == FACTORY, "Unsupported factory runtime")
    require(maker.nonce < 2**64 - 1, "Factory cannot increment its nonce")
    before = verify(root, address, evidence["account"], ())
    require(before.nonce == 0 and not before.code and before.storage_root == EMPTY_TRIE,
            "Expected an unused or prefunded address")
    salt = data(evidence["salt"], 32)
    init = data(evidence["init"], limit=56 + 255)
    require(predict(factory, salt, init) == address, "CREATE2 address mismatch")

    # Reconstruct every instruction, both PUSH20 operands, CODECOPY range
    # and the entire suffix. A different constructor has no inferred state.
    primary, secondary, runtime = init[1:21], init[24:44], init[56:]
    require(runtime and init == creation(runtime, primary, secondary), "Unsupported constructor")
    return Subject(runtime, int.from_bytes(primary, "big"), int.from_bytes(secondary, "big"))


def check(root, address, recovered, evidence, installed, *, factory=None):
    """Only PASS permits a match. UNKNOWN is distinct from a refutation."""
    try:
        require(type(recovered) is bytes and len(recovered) == 20 and any(recovered),
                "Expected the wallet's independently recovered signer")
        subject = authenticate(root, address, evidence, factory=factory)
    except (ValueError, KeyError, TypeError, OverflowError) as err:
        return {"verdict": "UNKNOWN", "reason": str(err)}
    if subject.runtime not in installed:
        return {"verdict": "UNKNOWN", "reason": "No prepared predicate for this runtime"}
    packet, pin = installed[subject.runtime]
    observations = {"storage:0": subject.primary, "storage:1": subject.secondary,
                    "wallet:signer": int.from_bytes(recovered, "big")}
    result = predicate.evaluate(packet, pin, subject.runtime, observations, property_id=PROPERTY)
    return dict(result, address="0x" + address.hex(), state_root="0x" + root.hex(),
                phase="counterfactual" if factory is not None else "deployed",
                signer="0x" + recovered.hex(), primary=hex(subject.primary), secondary=hex(subject.secondary))
