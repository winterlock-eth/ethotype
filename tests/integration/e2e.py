"""Run three isolated Kubo nodes and a local Ethereum chain. No public publication."""
import argparse
from pathlib import Path
import tempfile
import zlib

from chain import CONTROLLERS, rpc
from flow import PUBLISHER, expect_proof, fetch, cli, received, runtime_digest, scenario, size
from install_wallet import REPO
from local import run


def publish_rule(community, hours="48", domain=None):
    """Build the wallet's Lean rule offline, then pin that exact snapshot."""
    source = (REPO / "examples/wallet-rules/RightToExit.lean").read_text(encoding="utf-8")
    if hours == "0":
        source = source.replace("172800", "0").replace("within 48 hours", "immediately")
    with tempfile.TemporaryDirectory(prefix="ethotype-rule-") as tmp:
        author = dict(community, HOME=tmp)
        offline = author.copy()
        del offline["IPFS_PATH"]
        (Path(tmp) / "ethotype.toml").write_text('[properties]\nexit = "RightToExit.lean"\n')
        (Path(tmp) / "RightToExit.lean").write_text(source, encoding="utf-8")
        reviewed = cli(offline, PUBLISHER, "build")
        prop = cli(offline, PUBLISHER, "id", "exit")
        options = ["--domain", domain] if domain else []
        snapshot = cli(author, PUBLISHER, "publish", "--expect", reviewed, *options)
        if snapshot != reviewed:
            raise RuntimeError("Published catalog differs from the reviewed build")
        return prop, snapshot


def controller_proof(build, name, hours="48"):
    """Specialize the developer's local lemmas for the selected demo contract."""
    text = (REPO / "tests/contracts/Exit.lean").read_text(encoding="utf-8").replace("import ExitModel", "import Target")
    # The exporter compiles one standalone source. Embed the freshly built
    # runtimes so the lemmas reduce against the same instructions Anvil runs.
    for contract in CONTROLLERS:
        code = bytes.fromhex((build / f"{contract}.hex").read_text())
        literal = f"Demo.Code.mk {len(code)} {int.from_bytes(code, 'big')}"
        text = text.replace(f'runtime% "runtime/{contract}.hex"', literal)
    deadline = f"(BitVec.ofNat 256 {int(hours) * 3600})"
    negative, proof = {
        "ImmediateExit": (False, f"Exit.immediate_pass {deadline}"),
        "DelayedExit": (hours == "0", f"Exit.delayed_{'fail' if hours == '0' else 'pass'} {deadline} rfl"),
        "VendorVeto": (True, f"Exit.veto_fail {deadline}"),
    }[name]
    goal = "¬ Target.property Target.runtime" if negative else "Target.property Target.runtime"
    source = build / f"{name}Proof.lean"
    source.write_text(f"{text}\ntheorem certificate : {goal} := {proof}\n", encoding="utf-8")
    return source


def exercise(wallet_dir, hours):
    with scenario(wallet_dir) as lab:
        nodes = (lab.community, lab.developer, lab.client)
        print("Private loopback swarm:", run("ipfs", "version", env=lab.client))
        for role, env in zip(("community", "developer", "wallet"), nodes):
            print(role, run("ipfs", "id", "--format=<id>", env=env))
        prop, snapshot = publish_rule(lab.community, hours)
        print(f"Catalog {snapshot}")
        print(f"Property {prop} ({size(lab.community, prop)} bytes)", flush=True)

        block = rpc(lab.url, "eth_blockNumber")
        # Check from the author node so the wallet still starts cold.
        missing = cli(dict(lab.community, ETH_RPC_URL=lab.url), PUBLISHER, "check", prop,
                      lab.addresses["ImmediateExit"], status=2)
        print(f"Before publication: {missing}", flush=True)
        if not missing.startswith(f"UNKNOWN block={block} no valid proof"):
            raise RuntimeError("expected missing evidence for the known runtime")

        published = {}
        for name in CONTROLLERS:
            source = controller_proof(lab.build, name, hours)
            cid = cli(lab.developer, PUBLISHER, "publish", "proof", prop, lab.build / f"{name}.hex",
                      "--lean", source)
            data = fetch(lab.developer, PUBLISHER, cid)
            print(f"{name}: {len(data)} compressed bytes, {len(zlib.decompress(data))} proof bytes", flush=True)
            published[name] = cid
        if not received(lab.developer) or received(lab.client):
            raise RuntimeError("expected developer downloads and a cold verifier")
        print(f"Developer received {received(lab.developer)} bytes. Wallet starts at zero.")
        expected = {"ImmediateExit": 0, "DelayedExit": int(hours == "0"), "VendorVeto": 1, "Simple": 2}
        for name, status in expected.items():
            address = lab.addresses[name]
            before = received(lab.client)
            # Proof CIDs never enter the wallet. Compare its independent result only after it exits.
            print(f"$ ethotype check {prop} {address}", flush=True)
            result = lab.wallet("check", prop, address, status=status)
            print(result, flush=True)
            if name in published:
                digest = runtime_digest(lab.build / f"{name}.hex")
                expect_proof(result, ("PASS", "FAIL")[status], block, published[name], digest, url=lab.url)
            elif not result.startswith(f"UNKNOWN block={block} no valid proof"):
                raise RuntimeError(f"unexpected verdict for {name}: {result}")
            print(f"{name}: {received(lab.client) - before} new Bitswap bytes")
        if not received(lab.client):
            raise RuntimeError("wallet verified without receiving any Bitswap data")
        print(f"Wallet received {received(lab.client)} total Bitswap bytes. All verdicts matched.")


def main():
    parser = argparse.ArgumentParser(prog="./tools/examples ipfs", description=__doc__)
    parser.add_argument("--wallet-dir", type=Path, help="directory created by install_wallet.py")
    parser.add_argument("--hours", choices=["0", "48"], default="48")
    args = parser.parse_args()
    exercise(args.wallet_dir, args.hours)


if __name__ == "__main__":
    main()
