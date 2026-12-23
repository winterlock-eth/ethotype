# /// script
# requires-python = ">=3.11"
# dependencies = ["eth-account==0.13.7", "eth-hash[pycryptodome]==0.7.1", "rlp==4.1.0", "trie==3.1.0"]
# ///
"""End-to-end wallet recovery against disposable Anvil and private Kubo nodes."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import time
from unittest.mock import patch

from eth_account import Account
from eth_account.messages import encode_intended_validator

from chain import anvil, rpc
from formats import ROOT
from local import ETHOTYPE, run, swarm

sys.path.insert(0, str(ROOT))
from examples.recovery import account, guard, wallet
from examples.recovery.state import data, word, require

EXAMPLE = ROOT / "examples/recovery"
guard.PROGRAM = ETHOTYPE
# From here on the wallet can find neither Lean nor IPFS.
ALONE = dict.fromkeys(("PATH", "HOME", "ELAN_HOME", "XDG_DATA_HOME"), "/nonexistent")
AMOUNT = 12345


def hx(value):
    return "0x" + value.hex()


def send(url, sender, success=True, **details):
    tx = rpc(url, "eth_sendTransaction", {"from": sender, "gas": "0x100000", **details})
    deadline = time.monotonic() + 10
    while (receipt := rpc(url, "eth_getTransactionReceipt", tx)) is None:
        require(time.monotonic() < deadline, f"Timed out waiting for {tx}")
        time.sleep(0.02)
    require(receipt["status"] == hex(int(success)), f"Unexpected transaction status for {tx}")
    return receipt


def factory_contract(url, sender):
    code = account.FACTORY
    init = bytes([0x60, len(code)]) + bytes.fromhex("8060095f395ff3") + code
    return data(send(url, sender, data=hx(init))["contractAddress"], 20)


def anchor(url):
    # Local test harness acts as the trusted header source. Never extract
    # a root from the account witness or infer one from its first node.
    block = rpc(url, "eth_getBlockByNumber", "latest", False)
    return data(block["stateRoot"], 32), {"blockHash": block["hash"], "requireCanonical": True}


def witness(url, block, address, slots=()):
    keys = [hx(word(i)) for i in slots]
    return dict(proof=rpc(url, "eth_getProof", hx(address), keys, block),
                code=rpc(url, "eth_getCode", hx(address), block))


def sign(key, chain, address, nonce, recipient, amount):
    payment = word(int(recipient, 16)) + word(amount)
    payload = word(chain) + word(nonce) + payment
    signature = key.sign_message(encode_intended_validator(address, primitive=payload))
    return hx(payment + word(signature.v) + word(signature.r) + word(signature.s))


def execute(url, address, owner, second, shared):
    relayer, recipient = rpc(url, "eth_accounts")[:2]
    chain = int(rpc(url, "eth_chainId"), 16)

    def transfer(payload, success):
        before = int(rpc(url, "eth_getBalance", recipient, "latest"), 16)
        nonce = int(rpc(url, "eth_getStorageAt", hx(address), "0x2", "latest"), 16)
        send(url, relayer, success, to=hx(address), data=payload)
        after = int(rpc(url, "eth_getBalance", recipient, "latest"), 16)
        updated = int(rpc(url, "eth_getStorageAt", hx(address), "0x2", "latest"), 16)
        require(after - before == AMOUNT * success and updated == nonce + success,
                "Unexpected payment or nonce")

    # The recovered key signs. The transaction sender is a different EOA.
    signed = sign(owner, chain, address, 0, recipient, AMOUNT)
    transfer(signed, True)
    transfer(signed, False)  # consumed nonce
    transfer(sign(owner, chain + 1, address, 1, recipient, AMOUNT), False)
    transfer(sign(owner, chain, bytes(20), 1, recipient, AMOUNT), False)
    correct = sign(owner, chain, address, 1, recipient, AMOUNT)
    transfer(hx(word(1)) + correct[66:], False)  # changed recipient
    transfer(correct[:66] + word(AMOUNT + 1).hex() + correct[130:], False)
    transfer("0x01", False)
    transfer(hx(bytes(160)), False)
    transfer(sign(second, chain, address, 1, recipient, AMOUNT), shared)


def reject(root, target, envelope, factory=None):
    """Reject at the evidence layer, before any Lean replay."""
    try:
        wallet.authenticate(root, target, envelope, factory=factory)
    except ValueError:
        return
    raise AssertionError("Accepted inconsistent account evidence")


def exercise(url, verify):
    # One fresh test mnemonic, never displayed, saved, or sent to a node.
    Account.enable_unaudited_hdwallet_features()
    original, phrase = Account.create_with_mnemonic()
    recovered = Account.from_mnemonic(phrase)
    require(original.address == recovered.address, "Restore mismatch")
    expected = data(recovered.address, 20)
    other = Account.create()
    sender = rpc(url, "eth_accounts")[0]
    factory = factory_contract(url, sender)
    salt = word(42)
    plans = []
    for label, runtime, second in [
            ("single", account.SOLE_CODE, bytes(20)),
            ("empty-second", account.SHARED_CODE, bytes(20)),
            ("shared", account.SHARED_CODE, data(other.address, 20))]:
        init = account.creation(runtime, expected, second)
        target = account.predict(factory, salt, init)
        plans.append((label, target, init, runtime))
    # All directory entries claim the very same recovered signer.
    # Also exercise a balance-only account leaf alongside a proof of absence.
    send(url, sender, to=hx(plans[0][1]), value="0x1")
    root, block = anchor(url)
    initial = root
    maker = witness(url, block, factory)
    for label, target, init, runtime in plans:
        envelope = dict(account=witness(url, block, target), factory=maker, salt=hx(salt), init=hx(init))
        verify(label, root, target, expected, envelope, factory)
        reject(root, target, dict(envelope, salt=hx(word(43))), factory)
        reject(root, target, dict(envelope, factory=dict(maker, code="0x00")), factory)
        # A matching prediction and a genuine absence proof still cannot
        # justify an inference about a different constructor's storage writes.
        unknown = b"\x00" + init[1:]
        alternate = account.predict(factory, salt, unknown)
        reject(root, alternate, dict(envelope, account=witness(url, block, alternate),
                                     init=hx(unknown)), factory)
    for label, target, init, runtime in plans:
        send(url, sender, to=hx(factory), data=hx(salt + init))
        require(rpc(url, "eth_getCode", hx(target), "latest") == hx(runtime),
                "CREATE2 did not deploy the predicted runtime")
        send(url, sender, to=hx(target), value=hex(AMOUNT * 4))
    root, block = anchor(url)
    for label, target, init, runtime in plans:
        envelope = dict(account=witness(url, block, target, (0, 1)))
        verify(label, root, target, expected, envelope, None)
        reject(initial, target, envelope)
        reject(root, target, dict(account=dict(envelope["account"], code="0x00")))
        for change in ("missing", "value", "path", "duplicate"):
            altered = deepcopy(envelope)
            rows = altered["account"]["proof"]["storageProof"]
            second = next(row for row in rows if int(row["key"], 16) == 1)
            if change == "missing":
                rows.remove(second)
            elif change == "value":
                second["value"] = "0x0" if label == "shared" else "0x1"
            elif change == "path":
                second["proof"] = []
            else:
                second["key"] = hx(word(0))
            reject(root, target, altered)
    print("Rejected inconsistent deployment, code, root and storage evidence.", flush=True)
    for label, target, _, _ in plans:
        execute(url, target, recovered, other, label == "shared")
        print(f"{label}  signed ETH transfer succeeded. Second signer "
              + ("accepted" if label == "shared" else "rejected"), flush=True)


def publish(directory, publisher):
    """Compile reusable artifacts before the mnemonic or chain exists."""
    for name in ("ethotype.toml", "SoleSigner.lean", "Single.lean", "Shared.lean"):
        shutil.copyfile(EXAMPLE / name, directory / name)

    def cli(*args):
        return run(ETHOTYPE, *args, cwd=directory, env=publisher, timeout=360)

    cli("build")
    require(cli("id", "sole-signer") == wallet.PROPERTY, "Review the changed wallet property")
    require(cli("publish", "property", "sole-signer") == wallet.PROPERTY, "Publication mismatch")
    print("Wallet property", wallet.PROPERTY, flush=True)
    for code, source in ((account.SOLE_CODE, "Single.lean"), (account.SHARED_CODE, "Shared.lean")):
        (directory / "runtime.hex").write_text(hx(code))
        key = cli("publish", "proof", "sole-signer", "runtime.hex", "--lean", source)
        print(f"Published {source} for {len(code)} bytes  {key}", flush=True)


def prepare_wallet(directory, reader):
    """The vendor knows supported runtimes and a rule CID. IPFS supplies the rest."""
    installed = {}
    for name, code in (("single", account.SOLE_CODE), ("shared", account.SHARED_CODE)):
        runtime = directory / (name + ".hex")
        runtime.write_text(hx(code))
        output = directory / (name + ".json")
        pin = run(ETHOTYPE, "prepare", wallet.PROPERTY, runtime, "--out", output,
                  cwd=directory, env=reader, timeout=360)
        packet = output.read_bytes()
        installed[code] = (packet, pin)
        print(f"Prepared {name}  {len(packet)} bytes  {pin}", flush=True)
    return installed


def run_flow(out=None):
    with tempfile.TemporaryDirectory(prefix="ethotype-recovery-") as tmp:
        project = Path(tmp)
        build = out.absolute() if out else project / "wallet"
        build.mkdir(mode=0o700)
        with swarm() as (developer, reader):
            publish(project, developer)
            installed = prepare_wallet(build, reader)
        # Both IPFS daemons are stopped. No proof, Lean source or user key
        # is needed to evaluate a prepared predicate on observed state.
        results = []

        def verify(label, root, target, expected, envelope, factory):
            result = wallet.check(root, target, expected, envelope, installed, factory=factory)
            print(json.dumps({"candidate": label, **result}, sort_keys=True), flush=True)
            require(result["verdict"] == ("FAIL" if label == "shared" else "PASS"),
                    f"Unexpected wallet result for {label}")
            require(int(result["primary"], 16) == int.from_bytes(expected, "big"),
                    "Registry fixture mismatch")
            results.append(result)
            if factory is None and label == "shared":
                swapped = {account.SHARED_CODE: installed[account.SOLE_CODE]}
                wrong = wallet.check(root, target, expected, envelope, swapped)
                require(wrong["verdict"] == "UNKNOWN", "Runtime accepted the wrong predicate")
                altered = deepcopy(envelope)
                altered["account"]["proof"]["storageProof"] = []
                missing = wallet.check(root, target, expected, altered, installed)
                require(missing["verdict"] == "UNKNOWN", "Missing evidence gave a verdict")
            if factory is None and label == "single":
                other = bytes([expected[0] ^ 1]) + expected[1:]
                mismatch = wallet.check(root, target, other, envelope, installed)
                require(mismatch["verdict"] == "FAIL", "Accepted a different recovered key")

        with anvil(project) as url, patch.dict(os.environ, ALONE):
            exercise(url, verify)
        require(len(installed) == 2 and len(results) == 6, "Missing predicate or verdict")
        for before, after in zip(results[:3], results[3:], strict=True):
            for field in ("address", "prepared", "primary", "secondary", "signer"):
                require(before[field] == after[field], f"CREATE2 prediction changed for {field}")
            require(before["state_root"] != after["state_root"], "Expected distinct state roots")
        require(results[1]["prepared"] == results[2]["prepared"], "Expected the same guard")
        print("Two prepared predicates. Six wallet checks. No Lean or IPFS at wallet runtime.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="Keep prepared predicates and runtime hex in a new directory")
    args = parser.parse_args()
    if args.out and (args.out.exists() or args.out.is_symlink() or not args.out.parent.is_dir()):
        parser.error("--out must be a new directory with an existing parent")
    run_flow(args.out)
