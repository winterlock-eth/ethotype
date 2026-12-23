"""Rebuild from Solidity and deploy to a new local Prague chain."""
from contextlib import contextmanager
import json
from pathlib import Path
import re
import shutil
import tempfile
import time
from urllib.request import build_opener, ProxyHandler, Request

from local import daemon, run, PATH, HOME

DEMO = Path(__file__).resolve().parents[1] / "contracts"
CONTROLLERS = ("ImmediateExit", "DelayedExit", "VendorVeto")


def rpc(url, method, *params):
    body = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params)).encode()
    req = Request(url, body, {"Content-Type": "application/json"})
    with build_opener(ProxyHandler({})).open(req, timeout=10) as response:
        reply = json.load(response)
    if "error" in reply:
        raise RuntimeError(f"{method}: {reply['error']}")
    return reply["result"]


def receipt_of(url, tx):
    """Anvil may still be mining when it returns the hash."""
    deadline = time.monotonic() + 20
    while not (receipt := rpc(url, "eth_getTransactionReceipt", tx)) and time.monotonic() < deadline:
        time.sleep(0.05)
    if not receipt or receipt["status"] != "0x1":
        raise RuntimeError(f"transaction {tx} failed: {receipt}")
    return receipt


def deploy(url, root, name, *args, source="Exit.sol"):
    artifact = json.loads((root / "out" / source / f"{name}.json").read_text())
    data = artifact["bytecode"]["object"] + "".join(a[2:].zfill(64) for a in args)
    owner = rpc(url, "eth_accounts")[0]
    tx = rpc(url, "eth_sendTransaction", {"from": owner, "data": data, "gas": "0x400000"})
    receipt = receipt_of(url, tx)
    address = receipt["contractAddress"]
    code = rpc(url, "eth_getCode", address, receipt["blockNumber"])
    compiled = artifact["deployedBytecode"]["object"]
    if code == "0x" or code != compiled:
        raise RuntimeError(f"{name} runtime differs from compiler output")
    print(f"{name}  {address}  {len(bytes.fromhex(code[2:]))} bytes  keccak256 {rpc(url, 'web3_sha3', code)}")
    if args:
        (root / f"{name}.hex").write_text(compiled[2:])
        active = rpc(url, "eth_call", {"to": address, "data": "0x"}, "latest")
        if int(active, 16) != int(args[0], 16):
            raise RuntimeError(f"{name} unexpected initial implementation")
    return address


@contextmanager
def build_and_run(root):
    run("forge", "build", "--offline", cwd=root, env=dict(PATH=PATH, HOME=str(HOME)))
    with anvil(root) as url:
        yield url


@contextmanager
def anvil(root, *, trace_steps=False):
    cmd = ["anvil", "--host", "127.0.0.1", "--port", "0", "--hardfork", "prague", "--no-cors"]
    if trace_steps:
        cmd.append("--steps-tracing")
    with daemon(cmd, root, dict(PATH=PATH, HOME=str(root)), "Listening on") as log:
        port = re.search(r"Listening on 127\.0\.0\.1:(\d+)", log.read_text()).group(1)
        url = f"http://127.0.0.1:{port}"
        yield url


@contextmanager
def chain():
    with tempfile.TemporaryDirectory(prefix="ethotype-chain-") as tmp:
        root = Path(tmp)
        (root / "src").mkdir()
        for source in ("foundry.toml", "src/Exit.sol", "src/Policies.sol"):
            shutil.copyfile(DEMO / source, root / source)
        with build_and_run(root) as url:
            first = deploy(url, root, "Simple", source="Policies.sol")
            vendor = rpc(url, "eth_accounts")[1]
            deployed = {"Simple": first}
            for name in CONTROLLERS:
                args = (first, vendor) if name == "VendorVeto" else (first,)
                deployed[name] = deploy(url, root, name, *args)
            yield url, deployed, root
