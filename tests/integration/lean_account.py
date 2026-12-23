"""Check the initial configuration of real Lean Account proxies on private Anvil and IPFS nodes."""
import argparse
import json
from pathlib import Path
import re
import tempfile

from chain import anvil, rpc
from flow import expect_proof, cli, publish_example, received, runtime_digest, size
from install_wallet import install, validate
from local import HOME, PATH, run, swarm

REVISION = "c7b41de06c2dd47e38de9a50174bd767f01b182c"
ENV = dict(PATH=PATH, HOME=str(HOME))


def build(source, work):
    def git(*args):
        return run("git", *args, cwd=source, env=ENV)

    if git("rev-parse", "HEAD") != REVISION or git("diff", "--name-only", "HEAD", "--", "src", "foundry.toml"):
        raise ValueError(f"Expected clean Lean Account sources at {REVISION}")
    for path in ("lib/openzeppelin-contracts", "lib/account-abstraction"):
        pin = git("rev-parse", "HEAD:" + path)
        if git("-C", path, "rev-parse", "HEAD") != pin or git("-C", path, "diff", "--name-only", "HEAD"):
            raise ValueError(f"Expected clean {path} at {pin}")
    run("forge", "build", "--offline", "src/UniversalAccountFactory.sol", "src/verifiers/EcdsaVerifier.sol",
        "--out", work / "out", "--cache-path", work / "cache", cwd=source, env=ENV, timeout=120)


def artifact(work, name, field="bytecode"):
    path = work / "out" / f"{name}.sol" / f"{name}.json"
    return json.loads(path.read_text())[field]["object"]


def send(url, data, to=None):
    tx = {"from": rpc(url, "eth_accounts")[0], "gas": "0xf00000", "data": data}
    if to:
        tx["to"] = to
    key = rpc(url, "eth_sendTransaction", tx)
    receipt = rpc(url, "eth_getTransactionReceipt", key)
    if not receipt or receipt["status"] != "0x1":
        raise RuntimeError(f"Lean Account transaction failed: {key}")
    return receipt["contractAddress"]


def cast(*args):
    return run("cast", *args, env=ENV, cwd="/")


def read_address(url, factory, data):
    word = rpc(url, "eth_call", {"to": factory, "data": data}, "latest")
    if not re.fullmatch("0x0{24}[a-fA-F0-9]{40}", word):
        raise RuntimeError("Invalid address returned by the factory")
    return "0x" + word[-40:]


def deploy_factory(url, source, work):
    code = (source / "src/libraries/FrameCode.sol").read_text()
    helper = send(url, "0x" + re.search(r'constant FRAME_HELPER =\s+hex"([a-fA-F0-9]+)"', code)[1])
    factory = send(url, artifact(work, "UniversalAccountFactory") + helper[2:].zfill(64))
    # The factory's first CREATE constructs the bootloader. Predict it independently
    # of the ERC-1967 slot the wallet is about to inspect.
    bootloader = cast("compute-address", factory, "--nonce", "1").lower()
    initial = read_address(url, factory, cast("calldata", "initialImplementation()"))
    if initial.lower() != bootloader or rpc(url, "eth_getCode", bootloader, "latest") == "0x":
        raise RuntimeError("Unexpected bootloader")
    verifier = send(url, artifact(work, "EcdsaVerifier"))
    return factory, bootloader, verifier


def calldata(method, signers):
    return cast("calldata", f"{method}((address,bytes)[],uint256)", signers, "0")


def account(url, factory, verifier, keys):
    signers = "[" + ",".join(f"({verifier},{key})" for key in keys) + "]"
    return read_address(url, factory, calldata("getAddress", signers)), signers


def deploy_proxy(url, factory, signers):
    # Match the factory's salt without taking its eager initialization path.
    encoded = cast("abi-encode", "f((address,bytes)[],uint256)", signers, "0")
    send(url, cast("calldata", "deploy(bytes32)", cast("keccak", encoded)), factory)


def run_flow(source):
    with tempfile.TemporaryDirectory(prefix="ethotype-lean-account-") as tmp:
        work = Path(tmp)
        build(source, work)
        proxy = artifact(work, "ERC1967Proxy", "deployedBytecode")
        runtime = work / "proxy.hex"
        runtime.write_text(proxy[2:])
        digest = runtime_digest(runtime)
        with anvil(work) as url, swarm(publishers=2) as nodes:
            _, developer, client = nodes
            wallet = install(work / "wallet")
            client["ETH_RPC_URL"] = url
            factory, bootloader, verifier = deploy_factory(url, source, work)
            signer, other = rpc(url, "eth_accounts")[1:3]
            target, single = account(url, factory, verifier, [signer])
            second, pair = account(url, factory, verifier, [signer, other])
            print("Factory   ", factory)
            print("Bootloader", bootloader)
            print("Verifier  ", verifier)
            print("Signer    ", signer)
            prop, proof = publish_example("lean-account", runtime, *nodes)
            print("Check the proxy runtime and initial signer configuration.")

            def check(label, address, verdict, **overrides):
                expected = dict(bootloader=bootloader, verifier=verifier, signer=signer)
                expected.update(overrides)
                args = [a for k, v in expected.items() for a in ("--input", f"{k}={v}")]
                block = rpc(url, "eth_blockNumber")
                code = rpc(url, "eth_getCode", address, block)
                if code != ("0x" if verdict == "UNKNOWN" else proxy):
                    raise RuntimeError(f"Unexpected runtime at {address}")
                result = cli(client, wallet / "ethotype/__main__.py", "check", prop, address, *args,
                             status={"PASS": 0, "FAIL": 1, "UNKNOWN": 2}[verdict])
                if verdict != "UNKNOWN":
                    expect_proof(result, verdict, block, proof, digest, url=url)
                elif not result.startswith("UNKNOWN "):
                    raise RuntimeError(f"Expected UNKNOWN, got {result}")
                print(f"{address}  {label:<26} {verdict}")

            check("Before deployment", target, "UNKNOWN")
            deploy_proxy(url, factory, single)
            check("Deployed, uninitialized", target, "FAIL")
            send(url, calldata("initializeProxy", single), target)
            check("One expected signer", target, "PASS")
            check("Wrong signer", target, "FAIL", signer=other)
            check("Wrong bootloader", target, "FAIL", bootloader=other)
            check("Wrong verifier", target, "FAIL", verifier=other)
            send(url, calldata("create", pair), factory)
            check("Extra signer", second, "FAIL")
            if received(client) < size(developer, proof):
                raise RuntimeError("Expected proof download over IPFS")
            validate(wallet)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(prog="./tools/examples lean-account", description=__doc__)
    parser.add_argument("checkout", type=Path, help="Trusted local Lean Account checkout at " + REVISION)
    run_flow(parser.parse_args().checkout.resolve())
