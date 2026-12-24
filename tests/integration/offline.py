"""Check a proof graph once more, with the checker alone and without a network."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def replay(program, client, codes, row, claims):
    """claims lists predicate table, proof, contracts and used claims, in the order in which they are checked."""
    env = {"HOME": client["HOME"], "ELAN_HOME": client["ELAN_HOME"], "XDG_DATA_HOME": client["XDG_DATA_HOME"],
           "PATH": os.defpath}
    with tempfile.TemporaryDirectory(prefix="ethotype-offline-") as directory:
        work = Path(directory)
        for i, code in enumerate(codes):
            (work / f"c{i}.hex").write_text(code)
            (work / f"c{i}.digest").write_text(sha256(bytes.fromhex(code)).hexdigest())
        for i, (table, proof, _, _) in enumerate(claims):
            (work / f"n{i}.expr").write_bytes(table)
            (work / f"n{i}.pcc").write_bytes(proof)
        (work / "graph").write_text("".join(f"{positions} {used}\n" for _, _, positions, used in claims))
        (work / "values").write_text(" ".join(map(str, row)) + "\n")
        command = [program, "lean-check", "link-check", work]
        # Linux can take the network away from Lean and everything that it starts.
        unshare = shutil.which("unshare")
        if unshare and subprocess.run([unshare, "-Urn", "true"], capture_output=True).returncode == 0:
            command = [unshare, "-Urn", *command]
        done = subprocess.run(command, cwd=client["HOME"], env=env, capture_output=True, timeout=180)
    if (done.returncode, done.stdout) != (0, b"PASS\n"):
        raise RuntimeError(f"The offline replay disagrees with the online PASS: {done}")
