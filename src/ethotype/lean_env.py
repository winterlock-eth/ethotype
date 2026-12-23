"""Inspect checked model definitions or run Lean on an explicitly trusted file."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from ethotype.lean.modules import stage
from . import identity, models, project
from .identity import ROOT


def inspect_definition(rule: bytes, name: str) -> str:
    """Check the predicate and display a definition in the same model environment."""
    if len(name) > 256 or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", name):
        raise ValueError("Expected a model definition such as Exit.ExitWithin or Demo.Code.read")
    identity.check_installation()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "predicate.expr"
        path.write_bytes(rule)
        try:
            result = subprocess.run([ROOT / "lean/check", *models.stage(rule, Path(tmp)), "inspect", path, name],
                                    capture_output=True, timeout=240)
        except subprocess.TimeoutExpired as exc:
            raise ValueError(f"Lean timed out after {exc.timeout}s while inspecting {name}") from exc
        if result.returncode or not result.stdout.strip():
            if b"expected an installed model definition" in result.stderr:
                raise ValueError(f"{name} is not a definition in this property's model")
            raise ValueError("Lean could not check the predicate and print the model definition")
        return result.stdout.decode().strip()


def run(args) -> int:
    """Type-check one trusted local source. It can import Bytecode, ExitModel and the project's own model."""
    if len(args) != 2 or args[0] != "lean":
        raise ValueError("Usage: ethotype env lean Review.lean")
    source = Path(args[1])
    if source.suffix != ".lean" or not source.is_file():
        raise ValueError("Expected a trusted local .lean file")
    identity.check_installation()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        env = dict(os.environ, ELAN_TOOLCHAIN=(ROOT / "lean/lean-toolchain").read_text().strip(),
                   LEAN_PATH=str(work), MIMALLOC_ALLOW_THP="0")
        lean = ["lean", "-j1", "-s", "65536"]
        stage(work, env)
        if (own := project.model()) and own.resolve() != source.resolve():
            subprocess.run([*lean, "-o", work / f"{own.stem}.olean", own.absolute()], env=env, check=True)
        return subprocess.run([*lean, source.resolve()], env=env).returncode
