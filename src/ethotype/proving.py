"""Compile trusted developer sources into the same checked proof blocks used on IPFS."""
from hashlib import sha256
import shlex
import zlib

from ethotype.lean.runtime import read_runtime
from . import composition, content, identity, inputs, property_dag
from .display import progress


def compile_proof(rule, path, trusted_source, lean, using=None):
    """Return exact runtime bytes and one compressed, wallet-checked proof."""
    if trusted_source.suffix != ".lean" or not trusted_source.is_file():
        raise ValueError("--lean requires a trusted local Lean source file")
    trusted_source = trusted_source.resolve(strict=True)
    code = read_runtime(path)
    paths, _ = inputs.split(inputs.names(rule))
    if (paths and not using) or len(using or ()) > composition.MAX_PREMISES:
        raise ValueError("Use --using INDEX:PROPERTY ... for 1–8 premises")
    components, expected = [], []
    for index, key in using or ():
        term = property_dag.fetch(key)
        expected.append((composition.bind(paths, index, term), key))
        components.append((index, term))
    # lean/export replays the certificate with lean/check validate in a fresh
    # module path, including the general evaluator theorem for scalar inputs.
    raw = lean("prove", rule, code, trusted_source=trusted_source, components=components)
    if using and composition.premises(raw, code) != expected:
        raise ValueError("Composition differs from the requested properties")
    if not 0 < len(raw) <= composition.MAX_PROOF:
        raise ValueError("Empty proof or proof exceeds 256 KiB")
    return code, zlib.compress(raw, level=6)


def _starter(scalars):
    if not scalars:
        return """import Target

-- Try computation first. For a refutation, put ¬ before Target.property.
theorem certificate : Target.property Target.runtime := by
  unfold Target.property Target.runtime
  decide
"""
    args = " ".join(f"x{i}" for i in range(len(scalars)))
    return f"""import Target

-- Inputs in order: {", ".join(scalars)}
-- Replace this evaluator and its proof if the rule needs more than computation.
def evaluate ({args} : Nat) : Bool :=
  @decide (Target.property Target.runtime {args}) (by unfold Target.property; infer_instance)

theorem certificate ({args} : Nat) :
    Target.property Target.runtime {args} ↔ evaluate {args} = true := by
  simp [evaluate]
"""


def prove(prop, rule, path, lean, *, source=None, init=None, out=None, ref=None):
    """Write a starter or a local proof block, without publishing anything."""
    if (source is None) == (init is None) or (init is not None and out is not None):
        raise ValueError("Choose --init Proof.lean or --lean Proof.lean [--out FILE]")
    if init is not None and init.suffix != ".lean":
        raise ValueError("--init requires a new .lean file")
    destination = init or out or path.with_suffix(".pcc")
    if not destination.parent.is_dir():
        raise ValueError(f"Expected an existing output directory at {destination.parent}")
    if destination.exists() or destination.is_symlink():
        hint = "Choose a new .lean file" if init is not None else "Choose another path with --out FILE"
        raise ValueError(f"Refusing to overwrite {destination}. {hint}")
    if not path.is_file():
        raise ValueError(f"Expected runtime hex in a regular file at {path}")
    if identity.property_id(rule) != prop:
        raise ValueError("Property differs from the selected CID")
    paths, scalars = inputs.split(inputs.names(rule))
    if paths:
        raise ValueError("Code inputs require ethotype publish proof with --using INDEX:PROPERTY ...")
    # Preserve a built or fetched name for offline use. Pin remote references
    # to the CID that was just checked even if a domain changes later.
    selected = ref if ref and "/" not in ref else prop
    if init is not None:
        read_runtime(path)
        with destination.open("x", encoding="utf-8") as file:
            file.write(_starter(scalars))
        print(f"Created {destination}. Review the starter before compiling trusted Lean code.")
        print(shlex.join(["ethotype", "prove", selected, str(path), "--lean", str(init)]))
        return

    progress("Compiling trusted Lean source and checking the certificate locally…")
    code, block = compile_proof(rule, path, source, lean)
    with destination.open("xb") as file:
        file.write(block)
    print(f"CHECKED {destination} proof={content.cid(block)} property={prop} "
          f"runtime_sha256={sha256(code).hexdigest()}")
    wallet = [s.removeprefix("wallet:") for s in scalars if s.startswith("wallet:")]
    target = ["--runtime", str(path)] if len(wallet) == len(scalars) else ["ADDRESS"]
    flags = [arg for label in wallet for arg in ("--input", f"{label}=VALUE")]
    print("Run this command to get the verdict.")
    print(shlex.join(["ethotype", "check", selected, *target, "--proof", str(destination), *flags]))
