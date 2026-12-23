"""Install only the trusted checker and its model in a new directory."""
from pathlib import Path
import argparse
import shutil

REPO = Path(__file__).resolve().parents[2]
ROOT = REPO / "src"
VERIFIER = (
    "ethotype/__init__.py",
    "ethotype/composition.py", "ethotype/content.py", "ethotype/identity.py",
    "ethotype/inputs.py", "ethotype/models.py", "ethotype/verifier.py", "ethotype/predicate.py",
    "ethotype/lean/modules.py", "ethotype/lean/runtime.py", "ethotype/lean/lean-toolchain", "ethotype/lean/Bytecode.lean",
    "ethotype/lean/ExitModel.lean", "ethotype/lean/PccCodec.lean", "ethotype/lean/PccModel.lean", "ethotype/lean/Predicate.lean", "ethotype/lean/check", "ethotype/lean/Verify.lean",
)
FILES = VERIFIER + (
    "ethotype/__main__.py", "ethotype/cli.py", "ethotype/commands.py", "ethotype/ipfs.py",
    "ethotype/domains.py", "ethotype/ens.py", "ethotype/catalog.py", "ethotype/gateway.py", "ethotype/cache.py", "ethotype/dnssec.py",
    "ethotype/project.py", "ethotype/ethereum.py", "ethotype/property_dag.py",
    "ethotype/resolver.py", "ethotype/lean_env.py", "ethotype/bundle.py",
    "ethotype/display.py", "ethotype/proving.py", "ethotype/library.py",
    "ethotype/toolchain.py", "ethotype/manual.py",
)


def snapshot(directory, files=FILES):
    if directory.is_symlink() or not directory.is_dir():
        raise ValueError(f"expected a trusted wallet directory at {directory}")
    allowed = {directory / name for name in files}
    folders = {folder for f in allowed for folder in f.parents}
    for path in directory.rglob("*"):
        if path.is_symlink() or path not in (folders if path.is_dir() else allowed):
            raise ValueError(f"unexpected file or link in wallet: {path}")
    for name in files:
        path = directory / name
        if not path.is_file():
            raise ValueError(f"missing wallet file: {name}")
    return {name: (directory / name).read_bytes() for name in files}


def validate(directory, files=FILES):
    for name, data in snapshot(directory, files).items():
        if data != (ROOT / name).read_bytes():
            raise ValueError(f"wallet differs from the trusted checker: {name}")


def install_verifier(target):
    return install(target, VERIFIER)


def install(target, files=FILES):
    target.mkdir(mode=0o700)
    for name in files:
        path = target / name
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(ROOT / name, path)
    validate(target, files)
    return target


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    install(parser.parse_args().destination)
