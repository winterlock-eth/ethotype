"""Install the public, pinned EVM model in a private, reusable Lake workspace."""
import fcntl
import json
import os
from pathlib import Path
import subprocess
import tempfile

URL = "https://github.com/winterlock-eth/winterlock.git"
REVISION = "3d832aef49d5fc9a76ccb5fb1a49c368a78a2c0f"
PROJECT = "formal/owner-evm"
MODEL = ("OwnerEvm.Norm", "OwnerEvm.Steps", "Blanc.Lift.CheckFast",
         "Blanc.Lift.MutableCallPost", "Blanc.Lift.WalkKitSupport",
         "Blanc.Lift.Ecrecover", "Blanc.Lift.RuntimeInstall")
PRODUCER = ("OwnerEvm.Walk", "OwnerEvm.Fwd")


def checked_repo(path, expected):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=path, text=True).strip()

    if git("rev-parse", "HEAD") != expected or git("status", "--porcelain", "--untracked-files=no"):
        raise ValueError(f"Expected clean revision {expected} in {path}")


def prepare(producer=False):
    cache = Path.home() / ".cache/ethotype-evm"
    cache.parent.mkdir(mode=0o700, exist_ok=True)
    cache.mkdir(mode=0o700, exist_ok=True)
    checkout = cache / REVISION
    owner = checkout / PROJECT
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0")
    env.pop("ELAN_TOOLCHAIN", None)
    env.pop("LEAN_PATH", None)
    env.setdefault("LEAN_NUM_THREADS", "5")

    def run(*cmd, cwd=owner):
        subprocess.run(cmd, check=True, env=env, cwd=cwd)

    with (cache / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not checkout.exists():
            print("Fetching the pinned Winterlock EVM library…", flush=True)
            with tempfile.TemporaryDirectory(dir=cache) as tmp:
                stage = Path(tmp) / "source"
                run("git", "init", "-q", stage, cwd=tmp)
                run("git", "remote", "add", "origin", URL, cwd=stage)
                run("git", "sparse-checkout", "set", PROJECT, cwd=stage)
                run("git", "fetch", "--depth", "1", "origin", REVISION, cwd=stage)
                run("git", "checkout", "-q", "--detach", "FETCH_HEAD", cwd=stage)
                stage.rename(checkout)
        checked_repo(checkout, REVISION)
        packages = owner / ".lake/packages"
        lockfile = json.loads((owner / "lake-manifest.json").read_bytes())
        if not (owner / ".lake/ethotype-cache-ready").exists():
            print("Installing Lean dependencies and Mathlib imports…", flush=True)
            run("lake", "env", "true")
            # Only request the Mathlib imports of the pinned dependencies.
            imports = {line.split()[1] for pkg in ("blanc", "jaune")
                       for file in (packages / pkg).rglob("*.lean")
                       for line in file.read_text().splitlines() if line.startswith("import Mathlib.")}
            if not imports:
                raise ValueError("Missing Mathlib imports")
            run("lake", "exe", "cache", "get", *sorted(imports))
            (owner / ".lake/ethotype-cache-ready").touch()
        for pkg in lockfile["packages"]:
            checked_repo(packages / pkg["name"], pkg["rev"])
        print("Checking the EVM model build. Lake reuses compiled dependencies.", flush=True)
        run("lake", "--log-level=error", "build", *MODEL, *(PRODUCER if producer else ()))
    return owner
