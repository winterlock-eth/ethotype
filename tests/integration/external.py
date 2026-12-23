"""Publish an independent developer's exit proof to an unchanged wallet."""
import argparse
from pathlib import Path
import shutil
import tempfile

from chain import build_and_run, deploy, rpc
from e2e import publish_rule
from flow import expect_proof, cli, received, runtime_digest, size
from install_wallet import REPO, ROOT, install, snapshot
from local import run, swarm


def prepare(tmp):
    # No producer fixtures or bundled proof modules in the developer toolkit.
    tools = install(tmp / "developer")
    for name in ("export", "PccPack.lean", "Prove.lean"):
        shutil.copy(ROOT / "ethotype/lean" / name, tools / "ethotype/lean" / name)
    project = tmp / "strict-exit"
    (project / "src").mkdir(parents=True)
    for name in ("foundry.toml", "src/StrictExit.sol", "Proof.lean"):
        shutil.copyfile(REPO / "examples/strict-exit" / name, project / name)
    return tools / "ethotype/__main__.py", project


def negative_tests(developer, publisher, prop, runtime):
    def state():
        pins = run("ipfs", "pin", "ls", "--type=recursive", "-q", env=developer)
        return sorted(pins.splitlines()), run("ipfs", "--offline", "name", "resolve",
                                              developer["ETHOTYPE_PUBLISH_INDEX"], env=developer)

    original = state()
    for label, declaration in [
        ("unrelated theorem", "theorem certificate : True := trivial"),
        ("sorry", "theorem certificate : Target.property Target.runtime := by sorry"),
    ]:
        source = runtime.parent / "Invalid.lean"
        source.write_text(f"import Target\n{declaration}\n", encoding="utf-8")
        out = cli(developer, publisher, "publish", "proof", prop, runtime, "--lean", source, status=2)
        if out or state() != original:
            raise RuntimeError(f"Rejected {label} produced a CID, pin or publication")
        print(f"Rejected {label} without publication.")


def exercise(wallet, publisher, project, negatives):
    verifier = wallet / "ethotype/__main__.py"
    with build_and_run(project) as url, swarm(publishers=2) as nodes:
        community, developer, client = nodes
        client["ETH_RPC_URL"] = url
        first = rpc(url, "eth_accounts")[1]
        address = deploy(url, project, "StrictExit", first, source="StrictExit.sol")
        runtime = project / "StrictExit.hex"
        prop, snapshot = publish_rule(community)
        print(f"Catalog {snapshot}")
        if negatives:
            negative_tests(developer, publisher, prop, runtime)

        print(f"$ ethotype check {prop} {address}")
        block = rpc(url, "eth_blockNumber")
        missing = cli(client, verifier, "check", prop, address, status=2)
        print(missing)
        if not missing.startswith(f"UNKNOWN block={block} no valid proof"):
            raise RuntimeError("Expected no evidence for the new contract")

        print(f"$ ethotype publish proof {prop} StrictExit.hex --lean Proof.lean")
        proof = cli(developer, publisher, "publish", "proof", prop, runtime, "--lean", project / "Proof.lean")
        before = received(client)
        print(f"$ ethotype check {prop} {address}")
        result = cli(client, verifier, "check", prop, address)
        print(result)
        # Compare evidence only after the wallet discovers and verifies it.
        expect_proof(result, "PASS", block, proof, runtime_digest(runtime), url=url)
        delta = received(client) - before
        if delta < size(developer, proof):
            raise RuntimeError("Expected the wallet to retrieve the proof via Bitswap")
        print(f"PASS with {delta} new Bitswap bytes.")


def main():
    parser = argparse.ArgumentParser(prog="./tools/examples external", description=__doc__, allow_abbrev=False)
    parser.add_argument("--negative-tests", action="store_true", help="Also compile two invalid proof attempts")
    parser.add_argument("--wallet-dir", type=Path, help="Run an explicitly trusted, preinstalled wallet")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="ethotype-external-") as directory:
        tmp = Path(directory)
        wallet = args.wallet_dir.absolute() if args.wallet_dir else install(tmp / "wallet")
        original = snapshot(wallet)
        # A previous release can use older CLI entry points. The verification
        # model, kernel replay and dependency files must still match exactly.
        for name, data in original.items():
            if name not in ("ethotype/__main__.py", "ethotype/cli.py") and data != (ROOT / name).read_bytes():
                raise RuntimeError(f"Different checker file: {name}")
        publisher, project = prepare(tmp)
        exercise(wallet, publisher, project, args.negative_tests)
        if snapshot(wallet) != original:
            raise RuntimeError("The wallet installation changed")
        print("Wallet installation unchanged.")


if __name__ == "__main__":
    main()
