"""Private test harness for one verifier invocation without network access."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def replay(directory, client, prop, codes, rows, claims):
    # The pipe carries only values from this test, never a saved proof bundle.
    payload = (prop, [c.hex() for c in codes], rows,
               [(c.positions, c.rule.hex(), c.proof.hex()) for c in claims])
    env = {"HOME": str(directory), "ELAN_HOME": client["ELAN_HOME"],
           "PATH": os.pathsep.join((os.defpath, str(Path(client["ELAN_HOME"]) / "bin")))}
    command = [sys.executable, "-ISB", str(Path(__file__).resolve())]
    # Isolate Lean and all its descendants too when Linux permits it.
    unshare = shutil.which("unshare")
    if unshare and subprocess.run([unshare, "-Urn", "true"], env=env, capture_output=True).returncode == 0:
        command = [unshare, "-Urn", *command]
    subprocess.run(command, cwd=directory, env=env, input=json.dumps(payload).encode(),
                   check=True, timeout=180)


def deny_sockets(event, _):
    if event.startswith("socket."):
        raise RuntimeError("Unexpected socket access during offline replay")


if __name__ == "__main__":
    # -ISB excludes the checkout, user modules and site packages.
    sys.addaudithook(deny_sockets)
    sys.path.insert(0, os.getcwd())
    from ethotype.verifier import Claim, verify

    prop, codes, rows, claims = json.load(sys.stdin)
    result = verify(prop, tuple(map(bytes.fromhex, codes)), tuple(map(tuple, rows)),
                    tuple(Claim(tuple(pos), bytes.fromhex(rule), bytes.fromhex(proof))
                          for pos, rule, proof in claims))
    if result != (0,):
        raise RuntimeError(f"Offline replay disagrees with online PASS: {result}")
