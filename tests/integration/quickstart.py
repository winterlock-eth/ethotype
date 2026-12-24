"""Check two proofs of the same 48-hour exit rule without IPFS or Ethereum."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from formats import ROOT, cid, save_copy
from local import ETHOTYPE

PROPERTY = "bafyreic747h3bqm26rrealdkcn2ioe3bqtqx7cflwf7qxm6qj2sywfv6q4"
EXAMPLE = ROOT / "examples/quickstart"
CASES = (
    ("ImmediateExit", "PASS", "The owner can switch in one call."),
    ("VendorVeto", "FAIL", "The vendor can block the switch."),
)


def run(work):
    print("Can the owner switch implementations within 48 hours without the vendor?")
    print(f"Property {PROPERTY}")
    copy = work / "right-to-exit"
    if save_copy(copy, "right-to-exit", (EXAMPLE / "RightToExit.expr").read_bytes()) != PROPERTY:
        sys.exit("The rule in RightToExit.expr has another CID.")
    env = dict(os.environ, XDG_CACHE_HOME=str(work / "cache"))  # Do not list this copy in ethotype list later.
    for name, expected, explanation in CASES:
        runtime, proof = ROOT / f"tests/contracts/runtime/{name}.hex", EXAMPLE / f"{name}.zlib"
        print(f"Checking {name} with Lean...", flush=True)
        done = subprocess.run([ETHOTYPE, "check", "right-to-exit", runtime, "--proof", proof],
                              cwd=copy, env=env, stdout=subprocess.PIPE, text=True, timeout=300)
        digest = sha256(bytes.fromhex(runtime.read_text())).hexdigest()
        answer = f"{expected} source=runtime proof={cid(proof.read_bytes())} runtime_sha256={digest}\n"
        if (done.stdout, done.returncode) != (answer, ("PASS", "FAIL").index(expected)):
            sys.exit(f"Expected {expected} for {name}, got {done.returncode} {done.stdout}")
        print(f"{expected}  {name:<14} {explanation}")
    print("Both verdicts verified. The FAIL is a proved counterexample.")


if __name__ == "__main__":
    argparse.ArgumentParser(prog="./tools/examples quickstart", description=__doc__).parse_args()
    with tempfile.TemporaryDirectory(prefix="ethotype-quickstart-") as directory:
        run(Path(directory))
