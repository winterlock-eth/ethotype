"""Find or install the pinned Lean toolchain. Never download anything during a check."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

from . import manual
from .display import progress
from .identity import ROOT
from .lean.modules import stage

PIN = (ROOT / "lean/lean-toolchain").read_text().strip()
VERSION = PIN.rpartition(":v")[2]
RELEASE = f"https://github.com/leanprover/lean4/releases/download/v{VERSION}/"
# SHA-256 of the official archives, the same on github.com and releases.lean-lang.org.
ARCHIVES = {
    ("Linux", "x86_64"): ("lean-4.36.0-linux.tar.zst",
                          "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"),
    ("Linux", "aarch64"): ("lean-4.36.0-linux_aarch64.tar.zst",
                           "35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726"),
    ("Darwin", "x86_64"): ("lean-4.36.0-darwin.tar.zst",
                           "476f9dcf7bee6a070e39a6b15cab7ada48b0086bd91d6e61aa1a454d3da409ce"),
    ("Darwin", "arm64"): ("lean-4.36.0-darwin_aarch64.tar.zst",
                          "49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd"),
}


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


def _archive():
    """The official archive for this machine, if this Python can unpack it (3.14 or later)."""
    try:
        import compression.zstd  # noqa: F401
    except ImportError:
        return None
    return ARCHIVES.get((os.uname().sysname, os.uname().machine))


def _download(url, dest, digest):
    seen, done, shown = sha256(), 0, 0
    with urllib.request.urlopen(url, timeout=60) as response, dest.open("xb") as out:
        total = int(response.headers.get("Content-Length") or 0)
        while chunk := response.read(1 << 20):
            out.write(chunk)
            seen.update(chunk)
            done += len(chunk)
            if total and done * 10 // total > shown:
                shown = done * 10 // total
                progress(f"{shown * 10}% of {total // 10**6} MB")
    if seen.hexdigest() != digest:
        raise ValueError(f"The download from {url} does not match its published checksum. Nothing was installed.")


def _install(name, digest):
    """Unpack the official release only after its checksum matches. Elan can use the result too."""
    # Closing the terminal must not leave gigabytes behind.
    for ending in (signal.SIGHUP, signal.SIGTERM):
        signal.signal(ending, lambda *_: sys.exit(2))
    elan_home().mkdir(mode=0o755, parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=elan_home(), prefix=".ethotype-") as temp:
        work = Path(temp)
        _download(RELEASE + name, work / name, digest)
        progress("The checksum matches. Unpacking…")
        with tarfile.open(work / name, "r:zst") as tar:
            tar.extractall(work / "lean", filter="data")
        [folder] = (work / "lean").iterdir()
        dest = pinned().parent
        dest.parent.mkdir(exist_ok=True)
        try:
            folder.rename(dest)
        except OSError:
            # Another setup finished first.
            if not (pinned() / "lean").exists():
                raise


def setup():
    if not (pinned() / "lean").exists():
        archive, elan = _archive(), shutil.which("elan")
        if not archive and not elan:
            raise ValueError("Install Elan, the Lean version manager, from https://lean-lang.org/install/ "
                             "and run ethotype setup again. The npm package of Ethotype does not need it.")
        progress(f"Installing {PIN}. This downloads about 600 MB once and needs 4 GB of free disk space.")
        if archive:
            _install(*archive)
        else:
            subprocess.run([elan, "run", "--install", PIN, "lean", "--version"], stdout=sys.stderr, check=True)
    subprocess.run([pinned() / "lean", "--version"], stdout=sys.stderr, check=True)
    progress("Compiling the Lean models…")
    with tempfile.TemporaryDirectory() as work:
        stage(Path(work).resolve(), os.environ)
    progress(manual.install())
    print("Ethotype is ready. Try ethotype help tutorial.")
