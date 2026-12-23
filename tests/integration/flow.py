"""Shared fixtures and independent checks for private Ethotype integration runs."""
from contextlib import contextmanager
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from chain import chain, rpc
from install_wallet import REPO, ROOT, install, validate
from local import run, swarm

PUBLISHER = ROOT / "ethotype/__main__.py"


def cli(env, executable, *args, status=0, quiet=False):
    result = subprocess.run([executable, *args], env=env, cwd=env["HOME"], capture_output=True,
                            timeout=180, text=True)
    if result.stderr and (not quiet or result.returncode != status):
        print(result.stderr.rstrip(), flush=True)
    output = result.stdout.strip()
    if result.returncode != status:
        raise RuntimeError(f"ethotype {args[0]} returned {result.returncode}, expected {status}: {output}")
    return output


def publish_example(name, runtime, community, developer, client):
    """Build a single-rule example offline, then publish from two separate nodes."""
    example = REPO / "examples" / name
    with tempfile.TemporaryDirectory(prefix="ethotype-example-") as tmp:
        for path in (example / "ethotype.toml", *example.glob("*.lean")):
            (Path(tmp) / path.name).write_bytes(path.read_bytes())
        author = dict(community, HOME=tmp)
        offline = author.copy()
        del offline["IPFS_PATH"]
        cli(offline, PUBLISHER, "build", quiet=True)
        prop = cli(offline, PUBLISHER, "id", name)
        published = cli(author, PUBLISHER, "publish", "property", name, quiet=True)
    if published != prop:
        raise RuntimeError("Published property differs from the offline build")
    proof = cli(developer, PUBLISHER, "publish", "proof", prop, runtime,
                "--lean", example / "Proof.lean", quiet=True)
    if not received(developer) or received(client):
        raise RuntimeError("Expected developer downloads and a cold wallet")
    print("Property", prop)
    print("Proof   ", proof, f"({size(developer, proof)} bytes)")
    return prop, proof


def fetch(env, executable, *args):
    if not args[0].startswith("--"):
        args = ("--raw", *args)
    return subprocess.check_output([executable, "fetch", *args], env=env, cwd=env["HOME"], timeout=45)


def received(env):
    stats = json.loads(run("ipfs", "stats", "bitswap", "--enc=json", env=env))
    return stats["DataReceived"]


def size(env, cid):
    return json.loads(run("ipfs", "block", "stat", "--enc=json", cid, env=env))["Size"]


def runtime_digest(path):
    return sha256(bytes.fromhex(path.read_text())).hexdigest()


def expect_proof(result, verdict, block, proof, digest, *, url=None):
    """Compare the proof, code and chain provenance after independent discovery."""
    source = "source=runtime" if block is None else f"block={block}"
    expected = [verdict, source, f"proof={proof}", f"runtime_sha256={digest}"]
    if block is not None:
        block_hash = rpc(url, "eth_getBlockByNumber", block, False)["hash"]
        expected.append(f"block_hash={block_hash}")
    if result.split() != expected:
        raise RuntimeError(f"Expected {' '.join(expected)}, got {result}")


@dataclass
class Scenario:
    work: Path
    reader: Path
    url: str
    addresses: dict
    build: Path
    community: dict
    developer: dict
    client: dict

    def wallet(self, *args, status=0):
        return cli(self.client, self.reader, *args, status=status)


@contextmanager
def scenario(wallet_dir=None):
    """One local chain, two publishers and an unchanged, isolated wallet."""
    with tempfile.TemporaryDirectory(prefix="ethotype-flow-") as directory:
        work = Path(directory)
        wallet = wallet_dir.absolute() if wallet_dir else install(work / "wallet")
        validate(wallet)
        with chain() as deployment, swarm(publishers=2) as nodes:
            lab = Scenario(work, wallet / "ethotype/__main__.py", *deployment, *nodes)
            lab.client["ETH_RPC_URL"] = lab.url
            yield lab
        validate(wallet)
