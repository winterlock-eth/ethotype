"""Replay two proofs of the same 48-hour exit rule without IPFS or Ethereum."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from ethotype import verifier
from ethotype.lean.runtime import read_runtime

PROPERTY = "bafyreic747h3bqm26rrealdkcn2ioe3bqtqx7cflwf7qxm6qj2sywfv6q4"
EXAMPLE = ROOT / "examples/quickstart"
CASES = (
    ("ImmediateExit", 0, "The owner can switch in one call."),
    ("VendorVeto", 1, "The vendor can block the switch."),
)


def run():
    print("Can the owner switch implementations within 48 hours without the vendor?")
    print(f"Property {PROPERTY}")
    rule = (EXAMPLE / "RightToExit.expr").read_bytes()
    for name, expected, explanation in CASES:
        runtime = read_runtime(ROOT / f"tests/contracts/runtime/{name}.hex")
        claim = verifier.Claim((0,), rule, (EXAMPLE / f"{name}.zlib").read_bytes())
        print(f"Checking {name} with Lean...", flush=True)
        status, = verifier.verify(PROPERTY, (runtime,), ((),), (claim,))
        if status == 2:
            sys.exit(f"UNKNOWN  {name}. Run ethotype setup and check the example files.")
        label = ("PASS", "FAIL")[status]
        if status != expected:
            sys.exit(f"{label}  {name}. The verdict differs from the expected result.")
        print(f"{label}  {name:<14} {explanation}")
    print("Both verdicts verified. The FAIL is a proved counterexample.")


if __name__ == "__main__":
    argparse.ArgumentParser(prog="./tools/examples quickstart", description=__doc__).parse_args()
    run()
