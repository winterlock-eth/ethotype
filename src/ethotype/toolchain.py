"""Find or install the pinned Lean toolchain. Never download anything during a check."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from . import manual
from .display import progress
from .identity import ROOT
from .lean.modules import stage

PIN = (ROOT / "lean/lean-toolchain").read_text().strip()
VERSION = PIN.rpartition(":v")[2]


def elan_home():
    return Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")


def pinned():
    return elan_home() / "toolchains" / PIN.replace("/", "--").replace(":", "---") / "bin"


def environment():
    """Run children with this interpreter and the pinned Lean, ahead of any other lean on PATH."""
    path = [str(pinned()), os.environ.get("PATH", os.defpath), str(elan_home() / "bin"), str(Path.home() / ".foundry/bin")]
    os.environ.update(PATH=os.pathsep.join(path), ELAN_TOOLCHAIN=PIN, ETHOTYPE_PYTHON=sys.executable)


def installed():
    if (pinned() / "lean").exists():
        return True
    # Elan's proxy would download the toolchain now. Without Elan, accept only the exact version.
    lean = shutil.which("lean")
    if not lean or shutil.which("elan"):
        return False
    result = subprocess.run([lean, "--version"], capture_output=True, text=True, timeout=60)
    return f"version {VERSION}," in result.stdout


def require():
    if not installed():
        raise ValueError(f"Lean is not set up yet. Run ethotype setup once to install {PIN}.")


def setup():
    elan = shutil.which("elan")
    if not elan:
        raise ValueError("Install Elan, the Lean version manager, from https://lean-lang.org/install/ "
                         "and run ethotype setup again.")
    progress(f"Installing {PIN} with Elan. The first download is large.")
    subprocess.run([elan, "run", "--install", PIN, "lean", "--version"], stdout=sys.stderr, check=True)
    progress("Compiling the Lean models…")
    with tempfile.TemporaryDirectory() as work:
        stage(Path(work).resolve(), os.environ)
    progress(manual.install())
    print("Ethotype is ready. Try ethotype help tutorial.")
