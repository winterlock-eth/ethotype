"""Find the pinned Lean. The first command that needs it installs it.

A complete toolchain from Elan is used where it exists. Otherwise Ethotype unpacks the part of the
official release that Ethotype needs into its own folder. Elan's folder is shared with other Lean
projects, which would miss the rest.
"""
from functools import lru_cache
from hashlib import sha256
import os
from pathlib import Path, PurePosixPath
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
from .lean.modules import private_cache, stage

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


def own():
    data = Path(os.environ.get("XDG_DATA_HOME", ""))
    return (data if data.is_absolute() else Path.home() / ".local/share") / "ethotype" / f"lean-{VERSION}"


def places():
    """Folders that can hold the pinned lean. Keep the order in lean/check and lean/export the same."""
    return elan_home() / "toolchains" / PIN.replace("/", "--").replace(":", "---") / "bin", own() / "bin"


def pinned():
    return next((folder for folder in places() if (folder / "lean").exists()), None)


@lru_cache(maxsize=None)
def _modules():
    return frozenset((ROOT / "lean/needed.txt").read_text().split())


def needed(name):
    """Whether Ethotype uses this file of the official archive. That is about 1.2 of 3.1 GB.

    Left out are the C compiler, Lake, files for editors and static linking, and the parts of the Lean
    library that only metaprograms import.
    """
    path = PurePosixPath(name)
    parts = path.parts[1:]  # Without the name of the release.
    if len(parts) < 2 or parts[0] != "lib":
        return parts[:1] in (("LICENSE",), ("LICENSES",)) or parts in (("bin", "lean"), ("bin", "leanexport"), ("bin", "cadical"))
    base, _, suffix = path.name.partition(".")
    if base.startswith("lib"):
        shared = ".so" in path.name or suffix.endswith("dylib")
        return shared and parts[1:-1] in ((), ("lean",)) and not base.startswith(("libLLVM", "libclang", "libLake"))
    if parts[1] != "lean" or suffix not in ("olean", "olean.server", "olean.private", "ir", "ir.sig"):
        return False
    module = ".".join((*parts[2:-1], base))
    return module.partition(".")[0] in ("Init", "Std") or module in _modules()


def environment():
    """Run children with this interpreter and the pinned Lean, ahead of any other lean on PATH."""
    path = [*map(str, places()), os.environ.get("PATH", os.defpath), str(elan_home() / "bin"), str(Path.home() / ".foundry/bin")]
    # Without huge pages Lean starts faster. See lean/check.
    os.environ.update(PATH=os.pathsep.join(path), ELAN_TOOLCHAIN=PIN, ETHOTYPE_PYTHON=sys.executable,
                      MIMALLOC_ALLOW_THP="0")


def installed():
    if pinned():
        return True
    # Elan's proxy would download the toolchain now. Without Elan, accept only the exact version.
    lean = shutil.which("lean")
    if not lean or shutil.which("elan"):
        return False
    result = subprocess.run([lean, "--version"], capture_output=True, text=True, timeout=60)
    return f"version {VERSION}," in result.stdout


def require():
    if not installed():
        _prepare()
    private_cache()  # Says why if it can't be used. Most commands hide the output of Lean.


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
    """Unpack the official release only after its checksum matches."""
    dest = own()
    dest.parent.mkdir(mode=0o755, parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent, prefix=".setup-") as temp:
        work = Path(temp)
        _download(RELEASE + name, work / name, digest)
        progress("The checksum matches. Unpacking…")
        with tarfile.open(work / name, "r:zst") as tar:
            tar.extractall(work / "lean", filter=lambda member, path:
                           tarfile.data_filter(member, path) if member.isdir() or needed(member.name) else None)
        [folder] = (work / "lean").iterdir()
        try:
            folder.rename(dest)
        except OSError:
            # Another setup finished first.
            if not (dest / "bin/lean").exists():
                raise


def _prepare():
    if not pinned():
        archive, elan = _archive(), shutil.which("elan")
        if not archive and not elan:
            raise ValueError("Install Elan, the Lean version manager, from https://lean-lang.org/install/ "
                             "and run this command again. The npm package of Ethotype does not need it.")
        size = "takes 1.2 GB on disk, 2 GB while unpacking" if archive else "takes 3 GB on disk, 4 GB while unpacking"
        progress(f"Ethotype checks proofs with Lean {VERSION}. Installing it once. This downloads about 600 MB and {size}.")
        if archive:
            # Closing the terminal must not leave gigabytes behind.
            endings = (signal.SIGHUP, signal.SIGTERM)
            before = [signal.signal(ending, lambda *_: sys.exit(2)) for ending in endings]
            try:
                _install(*archive)
            finally:
                for ending, handler in zip(endings, before, strict=True):
                    signal.signal(ending, handler)
        else:
            subprocess.run([elan, "run", "--install", PIN, "lean", "--version"], stdout=sys.stderr, check=True)
    subprocess.run([pinned() / "lean", "--version"], stdout=sys.stderr, check=True)
    with tempfile.TemporaryDirectory() as work:
        stage(Path(work).resolve(), os.environ)
    progress(manual.install())


def setup():
    _prepare()
    print("Ethotype is ready. Try ethotype help tutorial.")
