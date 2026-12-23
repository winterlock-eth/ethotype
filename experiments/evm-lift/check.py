# /// script
# requires-python = ">=3.11"
# dependencies = ["eth-account==0.13.7", "eth-hash[pycryptodome]==0.7.1", "rlp==4.1.0", "trie==3.1.0"]
# ///
"""Verify the CREATE2 lifecycle proof and exercise the prepared wallet on Anvil."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "src"), str(HERE.parents[1])]
from ethotype import content, ipfs
from examples.recovery import account
import builder
import dependencies
import exchange
import wallet_test

# A locator for the example proof. The wallet selects its own property in policy.py.
PROOF = "bafkreidsex5kzvosulnyd37dhj7ecaz523dtc34sgr5tb6fx2h3hik55se"


def check(args):
    online = not (args.build or args.replay)
    tools = ["git", "lake", "lean", "anvil"]
    if args.publish or (online and ipfs.use_kubo()):
        tools.append("ipfs")
    missing = [tool for tool in tools if not shutil.which(tool)]
    if missing:
        raise ValueError(f"Missing tools: {', '.join(missing)}")
    if args.publish or (online and ipfs.use_kubo()):
        subprocess.run(["ipfs", "id", "--format=<id>"], stdout=subprocess.DEVNULL,
                       check=True, timeout=15)
    owner = dependencies.prepare(args.build)
    manifest = exchange.model_manifest(owner)
    with tempfile.TemporaryDirectory(prefix="ethotype-lifecycle-") as tmp:
        work = Path(tmp)
        lean = builder.compiler(work, owner)
        if args.build:
            print("Building the factory, constructor and payment proofs…", flush=True)
            builder.build(work, owner, lean, {"Single": account.SOLE_CODE, "Factory": account.FACTORY})
            rule, proof = exchange.local(work, producer=True)
        else:
            if online:
                print("Fetching the pinned property and proof from IPFS…", flush=True)
                try:
                    rule, proof = exchange.fetch(manifest, PROOF)
                except ipfs.IpfsError as err:
                    raise ValueError(f"{err}. To build locally, run ./tools/examples lifecycle --build") from err
            else:
                rule, proof = exchange.local(args.replay)
            builder.build(work, owner, lean)
        files = exchange.replay(work, lean, manifest, rule, proof, account.SOLE_CODE)

    packet = files["prepared.json"]
    wallet_test.run(packet, content.cid(packet))
    if args.out:
        args.out.mkdir()
        for name, data in files.items():
            (args.out / name).write_bytes(data)
        print(f"Saved {args.out}")
    if args.publish:
        exchange.publish(files)


def main():
    parser = argparse.ArgumentParser(description=__doc__, prog="./tools/examples lifecycle",
                                     epilog="Read via HTTPS by default. Set IPFS_PATH to read via Kubo.")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--build", action="store_true", help="produce the proof locally from the Lean sources")
    mode.add_argument("--replay", type=Path, metavar="DIR", help="use property.expr and proof.zlib from DIR")
    parser.add_argument("--out", type=Path, metavar="DIR", help="save the verified result to a new directory")
    parser.add_argument("--publish", action="store_true", help="pin the checked IPFS blocks after --build")
    args = parser.parse_args()
    if args.publish and not args.build:
        parser.error("--publish requires --build")
    if args.out and (args.out.exists() or args.out.is_symlink()):
        parser.error(f"output directory already exists: {args.out}")
    try:
        check(args)
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as err:
        sys.exit(f"Lifecycle check failed: {err}")


if __name__ == "__main__":
    main()
