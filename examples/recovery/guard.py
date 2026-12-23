"""Ask ethotype evaluate about a prepared predicate. That needs no Lean, no network and no settings."""
import os
from pathlib import Path
import subprocess
import tempfile

PROGRAM = os.environ.get("ETHOTYPE", "ethotype")


def evaluate(packet, pin, runtime, observations, *, prop):
    """pin and prop come from the wallet's own build, never from the supplier of the packet."""
    inputs = [arg for name, value in observations.items() for arg in ("--input", f"{name}={value}")]
    with tempfile.TemporaryDirectory() as work:
        guard, code = Path(work) / "guard.json", Path(work) / "code.hex"
        guard.write_bytes(packet)
        code.write_text(runtime.hex())
        try:
            done = subprocess.run([PROGRAM, "evaluate", guard, code, "--expect", pin, *inputs],
                                  capture_output=True, text=True, timeout=30)
        except (OSError, subprocess.SubprocessError) as err:
            return {"verdict": "UNKNOWN", "reason": str(err)}
    verdict, _, detail = done.stdout.rstrip("\n").partition(" ")
    # Accept an answer only if the status, the word and the rule agree.
    if {0: "PASS", 1: "FAIL"}.get(done.returncode) != verdict:
        return {"verdict": "UNKNOWN", "reason": detail or done.stderr.strip()}
    if detail != prop:
        return {"verdict": "UNKNOWN", "reason": "Wrong property"}
    return {"verdict": verdict, "property": prop, "prepared": pin}
