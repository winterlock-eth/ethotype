"""One proxy proof and independent implementation proofs across 100 funded accounts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
import tempfile
import tomllib
import zlib
from unittest.mock import patch

from chain import anvil, rpc
from flow import PUBLISHER, expect_proof, cli, received, size
from install_wallet import REPO, ROOT, install, validate
from local import run, swarm

sys.path.insert(0, str(ROOT))
from ethotype import ipfs

# Proxy delegates to slot 1. Both guards compare CALLER with slot 0, in opposite
# operand orders. The last implementation pays the entire balance to anyone.
PROXY = "5f5f5f5f6001545af400"
A = "335f5414600857005b5f5f5f5f47335af100"
B = "5f543314600857005b5f5f5f5f47335af100"
OPEN = "5f5f5f5f47335af100"
PAYMENT = 10**15
EXAMPLE = REPO / "examples/composition"


def digest(code):
    return sha256(bytes.fromhex(code)).hexdigest()


def transact(url, sender, **kwargs):
    tx = {"from": sender, "gas": "0x50000", **kwargs}
    key = rpc(url, "eth_sendTransaction", tx)
    receipt = rpc(url, "eth_getTransactionReceipt", key)
    if not receipt or receipt["status"] != "0x1":
        raise RuntimeError(f"Anvil transaction failed: {key}")
    return receipt


def deploy(url, sender, code, init="", value=0):
    # The nine bytes following the constructor copy and return the runtime.
    data = init + f"60{len(code)//2:02x}8060{len(init)//2+9:02x}5f395ff3" + code
    receipt = transact(url, sender, data="0x" + data, value=hex(value))
    address = receipt["contractAddress"]
    if rpc(url, "eth_getCode", address, receipt["blockNumber"]) != "0x" + code:
        raise RuntimeError("Deployment did not reproduce the expected runtime")
    return address


def proxy(url, sender, owner, implementation, alternate=None):
    # PUSH20 owner PUSH0 SSTORE, PUSH20 implementation PUSH1 1 SSTORE
    init = f"73{owner[2:]}5f5573{implementation[2:]}600155"
    if alternate:
        init += f"73{alternate[2:]}600255"
    return deploy(url, sender, PROXY, init, PAYMENT)


def payment(url, address, caller, expected):
    def balance(account):
        return int(rpc(url, "eth_getBalance", account, "latest"), 16)

    before = balance(caller)
    receipt = transact(url, caller, to=address)
    fee = int(receipt["gasUsed"], 16) * int(receipt["effectiveGasPrice"], 16)
    if balance(caller) + fee - before != expected or balance(address) != PAYMENT - expected:
        raise RuntimeError(f"Incorrect payout from {address} to {caller}")


def deploy_accounts(url):
    sender, owner, outsider = rpc(url, "eth_accounts")[:3]
    implementations = {}
    for name, code in (("A", A), ("B", B), ("Open", OPEN)):
        impl = deploy(url, sender, code)
        implementations[name] = impl
        # Exercise real calls on disposable proxies before checking untouched accounts.
        test = proxy(url, sender, owner, impl)
        if code == OPEN:
            payment(url, test, outsider, PAYMENT)
        else:
            payment(url, test, outsider, 0)
            payment(url, test, owner, PAYMENT)
    print("Payouts on Anvil: A and B paid only the owner. Open paid the outsider.")
    accounts = [proxy(url, sender, owner, implementations["A"]) for _ in range(100)]
    if len(set(accounts)) != 100:
        raise RuntimeError("Expected 100 distinct proxy addresses")
    return accounts, implementations, owner, outsider


def set_implementation(url, address, implementation, slot=1):
    # Test-only storage mutation. This minimal proxy has no upgrade entry point.
    rpc(url, "anvil_setStorageAt", address, hex(slot), "0x" + implementation[2:].zfill(64))
    rpc(url, "evm_mine")
    if int(rpc(url, "eth_getStorageAt", address, hex(slot), "latest"), 16) != int(implementation, 16):
        raise RuntimeError("Implementation pointer did not change")


def publish_rules(community, sources):
    """Build trusted rules concurrently in the author's own temporary workspaces."""
    def publish(label):
        source = sources[label]
        spec = tomllib.loads((source / "ethotype.toml").read_text())["properties"][label]
        file = spec if isinstance(spec, str) else spec["file"]
        if Path(file).name != file or not file.endswith(".lean"):
            raise ValueError(f"Expected a local Lean file for {label}")
        entry = json.dumps(file) if isinstance(spec, str) else (
            f'{{ file = {json.dumps(file)}, inputs = {json.dumps(spec["inputs"])} }}')
        with tempfile.TemporaryDirectory(prefix="ethotype-rule-") as tmp:
            directory = Path(tmp)
            (directory / "ethotype.toml").write_text(f"[properties]\n{label} = {entry}\n")
            (directory / file).write_bytes((source / file).read_bytes())
            author = dict(community, HOME=tmp)
            offline = author.copy()
            del offline["IPFS_PATH"]
            run(PUBLISHER, "build", env=offline, cwd=tmp, timeout=600)
            reviewed = cli(offline, PUBLISHER, "id", label)
            published = run(PUBLISHER, "publish", "property", label, env=author, cwd=tmp, timeout=600)
            if reviewed != published:
                raise RuntimeError(f"Published {label} differs from the offline build")
            return label, reviewed

    with ThreadPoolExecutor(max_workers=3) as pool:
        return dict(pool.map(publish, sources))


def publish_proof(node, rule, source, code, *premises):
    uses = ["--using", *(f"{index}:{cid}" for index, cid in premises)] if premises else []
    with tempfile.TemporaryDirectory(prefix="ethotype-proof-") as tmp:
        runtime = Path(tmp) / "runtime.hex"
        runtime.write_text(code)
        proof = run(PUBLISHER, "publish", "proof", rule, runtime, "--lean", source, *uses,
                    env=node, cwd=node["HOME"], timeout=600)
    print(f"{source.stem:<8} {proof}  {size(node, proof)} bytes")
    return proof


def expect_graph(line, verdict, block, link, url, codes, components):
    suffix = f" codes={','.join(codes)} components={','.join(components)}"
    if not line.endswith(suffix):
        raise RuntimeError(f"Unexpected component evidence: {line}")
    expect_proof(line.removesuffix(suffix), verdict, block, link, digest(PROXY), url=url)


def run_flow():
    with tempfile.TemporaryDirectory(prefix="ethotype-composition-") as tmp, anvil(Path(tmp)) as url, \
            swarm(publishers=4) as nodes:
        community, router, developer, architect, client = nodes
        wallet = install(Path(tmp) / "wallet")
        client["ETH_RPC_URL"] = url
        with ThreadPoolExecutor(max_workers=1) as pool:
            sources = dict.fromkeys(("delegates", "owner-only", "guarded"), EXAMPLE)
            rules_job = pool.submit(publish_rules, community, sources)
            accounts, implementations, owner, other = deploy_accounts(url)
            rules = rules_job.result()
        target = accounts[0]
        print("Owner-only property", rules["owner-only"])

        with ThreadPoolExecutor(max_workers=2) as pool:
            proxy_job = pool.submit(publish_proof, router, rules["delegates"], EXAMPLE / "Proxy.lean", PROXY)
            link = publish_proof(architect, rules["owner-only"], EXAMPLE / "Link.lean", PROXY,
                                 (0, rules["delegates"]), (1, rules["guarded"]))
            delegation = proxy_job.result()
        if not received(router) or not received(architect) or received(client):
            raise RuntimeError("Expected developer downloads and a cold wallet")

        def check(label, addresses, signer, expected, impl=None, child=None):
            # The wallet receives no component CIDs. Check its discoveries after it exits.
            verdicts = expected.split() if " " in expected else [expected] * len(addresses)
            more = [arg for addr in addresses[1:] for arg in ("--also", addr)]
            block = rpc(url, "eth_blockNumber")
            args = ("check", rules["owner-only"], addresses[0], "--input", f"owner={signer}", *more)
            if more and expected == "PASS":
                output = run(wallet / "ethotype/__main__.py", *args, env=client, cwd=client["HOME"], timeout=600)
            else:
                status = 1 if "FAIL" in verdicts else 2 if "UNKNOWN" in verdicts else 0
                output = cli(client, wallet / "ethotype/__main__.py", *args, status=status)
            lines = output.splitlines()
            for address, line, verdict in zip(addresses, lines, verdicts, strict=True):
                if more:
                    if not line.startswith(address + " "):
                        raise RuntimeError(f"Missing wallet result for {address}")
                    line = line[len(address) + 1:]
                if verdict == "UNKNOWN":
                    if not line.startswith("UNKNOWN "):
                        raise RuntimeError(f"Expected UNKNOWN, got {line}")
                else:
                    expect_graph(line, verdict, block, link, url,
                                 [implementations[impl]], [delegation, child])
            print(f"{label:<46} {expected}")

        check("A before implementation proof", [target], owner, "UNKNOWN")
        with ThreadPoolExecutor(max_workers=2) as pool:
            a = pool.submit(publish_proof, developer, rules["guarded"], EXAMPLE / "A.lean", A)
            proof_b = publish_proof(developer, rules["guarded"], EXAMPLE / "B.lean", B)
            proof_a = a.result()
        before = received(client)
        check("100 distinct proxies using implementation A", accounts, owner, "PASS", "A", proof_a)
        print(f"100-account batch received {received(client) - before} new Bitswap bytes")
        check("Wrong expected owner", [target], other, "FAIL", "A", proof_a)
        sender = rpc(url, "eth_accounts")[0]
        alternate = proxy(url, sender, other, implementations["A"])
        check("Same code pair, different owners", [target, alternate], owner, "PASS FAIL", "A", proof_a)

        set_implementation(url, target, implementations["B"])
        check("Same proxy after slot 1 changes to B", [target], owner, "PASS", "B", proof_b)
        mixed = cli(client, wallet / "ethotype/__main__.py", "check", rules["owner-only"], target,
                    "--input", f"owner={owner}", "--also", accounts[1], status=2)
        if not mixed.startswith("UNKNOWN ") or len(mixed.splitlines()) != 1:
            raise RuntimeError(f"Expected rejection of mixed A/B batch, got {mixed}")
        print(f"{'Different implementations in one batch':<46} UNKNOWN")

        set_implementation(url, target, implementations["Open"])
        check("Unrestricted implementation without proof", [target], owner, "UNKNOWN")
        # Confirm the outsider can now withdraw and advertise a valid
        # certificate for the wrong bytes. Confirm discovery independently.
        payment(url, target, other, PAYMENT)
        with patch.dict(os.environ, developer, clear=True):
            ipfs.announce(rules["guarded"], digest(OPEN), proof_a)
        with patch.dict(os.environ, client, clear=True):
            if proof_a not in ipfs.discover(rules["guarded"], digest(OPEN)):
                raise RuntimeError("Mislabelled proof was not discoverable")
        check("A's proof advertised for unrestricted code", [target], owner, "UNKNOWN")
        # A provider can also rewrite the digest and size in the header. The
        # certificate body must still prove the claim for the observed bytes.
        with patch.dict(os.environ, developer, clear=True):
            _, body = zlib.decompress(ipfs.get(proof_a)).split(b"\n", 1)
            header = f"proof-v2 PASS {len(OPEN)//2} {digest(OPEN)}\n".encode()
            forged = ipfs.put(zlib.compress(header + body))
            ipfs.announce(rules["guarded"], digest(OPEN), forged)
        with patch.dict(os.environ, client, clear=True):
            if forged not in ipfs.discover(rules["guarded"], digest(OPEN)):
                raise RuntimeError("Rewritten proof was not discoverable")
        check("Rewritten header, unrelated proof body", [target], owner, "UNKNOWN")
        validate(wallet)


if __name__ == "__main__":
    argparse.ArgumentParser(prog="./tools/examples composition", description=__doc__).parse_args()
    run_flow()
