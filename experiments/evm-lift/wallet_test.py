# /// script
# requires-python = ">=3.11"
# dependencies = ["eth-account==0.13.7", "eth-hash[pycryptodome]==0.7.1", "rlp==4.1.0", "trie==3.1.0"]
# ///
"""Exercise a previously pinned payment predicate on a local Prague chain."""
import argparse
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests/integration"))
import recovery_flow as flow
from policy import evaluate
from examples.recovery import state, wallet
from examples.recovery.state import require


def exercise(url, packet, pin):
    seen = []

    def check(label, root, target, signer, evidence, factory):
        # The local Anvil chain supplies the test's trusted block header.
        current, block = flow.anchor(url)
        require(current == root, "Unexpected state change")
        precompile = (1).to_bytes(20, "big")
        witness = flow.witness(url, block, precompile)
        require(not state.verify(root, precompile, witness, ()).code, "Expected empty precompile code")
        if factory is None:
            # The single-signer payment rule only needs slot 0.
            account = state.verify(root, target, flow.witness(url, block, target, (0,)), (0,))
            code, primary = account.code, account.slots[0]
        else:
            subject = wallet.authenticate(root, target, evidence, factory=factory)
            code, primary = subject.runtime, subject.primary

        def verdict(address):
            observations = {"storage:0": primary, "wallet:signer": address}
            return evaluate(packet, pin, code, observations)["verdict"]

        expected = int.from_bytes(signer, "big")
        result = verdict(expected)
        if label == "single":
            require(result == "PASS" and verdict(expected ^ 1) == "FAIL", "Wrong signer verdict")
        else:
            require(result == "UNKNOWN", "Unproved runtime accepted")
        phase = "deployed" if factory is None else "predicted"
        print(f"{phase} {label} {result}")
        seen.append((target, code, primary, result))

    flow.exercise(url, check)
    require(len(seen) == 6 and seen[:3] == seen[3:], "Prediction disagrees with deployment")


def transact(url, sender, target, payload, gas):
    """Send a plain transaction and independently check the frame entry budget."""
    overhead = 21000 + sum(16 if byte else 4 for byte in payload)
    tx = flow.send(url, sender, to=flow.hx(target), gas=hex(gas + overhead), data=flow.hx(payload))
    trace = flow.rpc(url, "debug_traceTransaction", tx["transactionHash"], {"disableStorage": True})
    first = trace["structLogs"][0]
    require(first["pc"] == 0 and int(str(first["gas"]), 0) == gas, "Wrong frame entry budget")


def withdraw(url, packet, pin):
    """Prefund a prediction, deploy via CREATE2 and spend the entire balance."""
    owner, recipient = flow.Account.create(), flow.Account.create().address
    signer = state.data(owner.address, 20)
    secondary = state.data(flow.Account.create().address, 20)
    relayer = flow.rpc(url, "eth_accounts")[0]
    factory = flow.factory_contract(url, relayer)
    salt = state.word(77)
    init = flow.account.creation(flow.account.SOLE_CODE, signer, secondary)
    raw = flow.account.predict(factory, salt, init)
    address = flow.hx(raw)
    amount = 10**16
    flow.send(url, relayer, to=address, value=hex(amount))
    root, block = flow.anchor(url)
    envelope = dict(account=flow.witness(url, block, raw), factory=flow.witness(url, block, factory),
                    salt=flow.hx(salt), init=flow.hx(init))
    predicted = wallet.authenticate(root, raw, envelope, factory=factory)
    expected = int.from_bytes(signer, "big")
    before = {"storage:0": predicted.primary, "wallet:signer": expected}
    require(evaluate(packet, pin, predicted.runtime, before)["verdict"] == "PASS",
            "Prediction failed")

    def simulate():
        request = {"from": relayer, "to": flow.hx(factory), "data": flow.hx(salt + init)}
        return state.data(flow.rpc(url, "eth_call", request, "latest"), 32)

    require(simulate() == bytes(12) + raw, "Factory returned the wrong address")
    transact(url, relayer, factory, salt + init, 110000)
    require(simulate() == bytes(32), "Repeat CREATE2 should report a collision")
    root, block = flow.anchor(url)
    flow.reject(root, raw, dict(envelope, account=flow.witness(url, block, raw),
                                factory=flow.witness(url, block, factory)), factory)
    slots = (0, 1, 2)
    live = state.verify(root, raw, flow.witness(url, block, raw, slots), slots)
    primary, second, nonce = live.slots
    require(live.code == predicted.runtime and (primary, second) == (expected, int.from_bytes(secondary, "big")),
            "Factory installed unexpected code or signers")
    print("CREATE2 installed the predicted runtime and both slots with 110,000 gas at PC 0.")
    obs = {"storage:0": primary, "wallet:signer": int.from_bytes(signer, "big")}
    receipt = evaluate(packet, pin, live.code, obs)
    require(receipt["verdict"] == "PASS" and nonce == 0, "Unexpected account setup")

    def balance(target):
        return int(flow.rpc(url, "eth_getBalance", target, "latest"), 16)

    require(balance(address) == amount and balance(recipient) == 0, "Unexpected opening balances")
    chain = int(flow.rpc(url, "eth_chainId"), 16)
    payload = flow.sign(owner, chain, raw, nonce, recipient, amount)
    transact(url, relayer, raw, state.data(payload, 160), 75000)
    require(balance(address) == 0 and balance(recipient) == amount, "Incorrect payment")
    require(int(flow.rpc(url, "eth_getStorageAt", address, "0x2", "latest"), 16) == 1, "Wrong nonce")
    print("Full balance paid to a fresh address with 75,000 gas at PC 0. Nonce advanced to 1.")


def exhausted_factory(url):
    """The factory needs one remaining protocol nonce to execute CREATE2."""
    relayer = flow.rpc(url, "eth_accounts")[0]
    factory = flow.factory_contract(url, relayer)
    salt = state.word(55)
    init = flow.account.creation(flow.account.SOLE_CODE, bytes.fromhex("11" * 20), bytes(20))
    target = flow.account.predict(factory, salt, init)
    maximum = 2**64 - 1
    flow.rpc(url, "anvil_setNonce", flow.hx(factory), hex(maximum))
    flow.rpc(url, "evm_mine")
    root, block = flow.anchor(url)
    maker = flow.witness(url, block, factory)
    require(state.verify(root, factory, maker, ()).nonce == maximum, "Expected exhausted factory nonce")
    envelope = dict(account=flow.witness(url, block, target), factory=maker,
                    salt=flow.hx(salt), init=flow.hx(init))
    flow.reject(root, target, envelope, factory)
    print("Rejected a factory with an exhausted nonce.")


def run(packet, pin):
    initial = evaluate(packet, pin, flow.account.SOLE_CODE, {"storage:0": 7, "wallet:signer": 7})
    require(initial["verdict"] == "PASS", initial.get("reason", "Wrong lifecycle decision"))
    with tempfile.TemporaryDirectory() as tmp, flow.anvil(Path(tmp), trace_steps=True) as url:
        with patch("subprocess.Popen", side_effect=AssertionError("runtime process")):
            exercise(url, packet, pin)
            withdraw(url, packet, pin)
            exhausted_factory(url)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("--pin", required=True, help="trusted prepared CID from local replay")
    args = parser.parse_args()
    try:
        run(args.packet.read_bytes(), args.pin)
    except (ValueError, OSError, RuntimeError) as err:
        sys.exit(f"Wallet check failed: {err}")
