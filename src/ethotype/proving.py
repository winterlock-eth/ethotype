"""Compile trusted developer sources into the same checked proof blocks used on IPFS."""
from hashlib import sha256
from pathlib import Path
import shlex
import tempfile
import zlib

from ethotype.lean.runtime import read_runtime
from . import composition, content, identity, inputs, ipfs, property_dag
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
        raise ValueError("Empty proof or proof exceeds 1 MiB")
    return code, zlib.compress(raw, level=6)


def _starter(scalars, holds=True):
    if not scalars:
        return f"""import Target

-- Lean computes the answer. Replace the last line if a rule needs more than that.
-- To prove that the rule does not hold, put ¬ before Target.property.
-- As long as you leave this file as it is, ethotype prove tries both.
theorem certificate : {'' if holds else '¬ '}Target.property Target.runtime := by
  unfold Target.property Target.runtime
  decide +kernel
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


def _label(ref):
    """A short name for files that belong to this rule."""
    name = ref.rsplit("/", 1)[-1]
    return name if content.SLUG.fullmatch(name) and not content.valid(name, content.DAG) else name[-8:]


def _ours(path):
    """Whether this file is a proof from an earlier run, which a new one may replace."""
    if path.is_symlink() or not path.is_file():
        return False
    try:
        return composition.unpack(path.read_bytes()).startswith(b"proof-v2 ")
    except (ValueError, zlib.error):
        return False


def saved(ref, code):
    """Proofs in this directory for exactly this runtime. The checker decides whether they are valid."""
    label, found = _label(ref), []
    for path in sorted(Path(".").glob("*.pcc")):
        name = path.name.split(".")
        if len(name) > 2 and name[-2] != label or path.is_symlink() or not path.is_file():
            continue
        try:
            if path.stat().st_size > ipfs.MAX_BLOCK:
                continue
            block = path.read_bytes()
            header = composition.unpack(block)[:200].split(b"\n")[0].split(b" ")
        except (OSError, ValueError, zlib.error):
            continue
        if header[2:4] == [str(len(code)).encode(), sha256(code).hexdigest().encode()]:
            found.append((len(name) < 3, path, block))
    return [(path, block) for _, path, block in sorted(found)[:4]]


def prove(prop, rule, path, lean, *, source=None, out=None, ref=None):
    """Compile a proof into a local file. Without a source, start with one that lets Lean compute the answer."""
    ref = ref or prop
    label = _label(ref)
    destination = out or Path(f"{path.stem}.{label}.pcc")
    if not destination.parent.is_dir():
        raise ValueError(f"Expected an existing output directory at {destination.parent}")
    if (destination.exists() or destination.is_symlink()) and (out or not _ours(destination)):
        raise ValueError(f"Refusing to overwrite {destination}. Choose another path with --out FILE")
    if not path.is_file():
        raise ValueError(f"Expected runtime hex in a regular file at {path}")
    if identity.property_id(rule) != prop:
        raise ValueError("Property differs from the selected CID")
    paths, scalars = inputs.split(inputs.names(rule))
    if paths:
        raise ValueError("Code inputs require ethotype publish proof with --using INDEX:PROPERTY ...")
    read_runtime(path)
    untouched = False
    if source is None:
        source = Path("".join(part.capitalize() for part in label.split("-")) + ".proof.lean")
        if not source.exists():
            with source.open("x", encoding="utf-8") as file:
                file.write(_starter(scalars))
            progress(f"Created {source}, a first proof that lets Lean compute the answer.")
        untouched = not scalars and source.read_bytes() == _starter(scalars).encode()
    if not source.is_file():
        raise ValueError(f"Expected a Lean proof in a regular file at {source}")
    progress(f"Compiling and checking {source}…")
    try:
        code, block = compile_proof(rule, path, source, lean)
    except ValueError as err:
        try:
            if not untouched:
                raise err
            with tempfile.TemporaryDirectory() as work:
                opposite = Path(work) / source.name
                opposite.write_text(_starter(scalars, holds=False), encoding="utf-8")
                code, block = compile_proof(rule, path, opposite, lean)
        except ValueError:
            raise ValueError(f"{err}\n\nThis proof is not enough. Edit {source} and run the same command again.") from None
    with tempfile.NamedTemporaryFile(dir=destination.parent, delete=False) as file:
        file.write(block)
    Path(file.name).chmod(0o644)
    Path(file.name).replace(destination)
    print(f"CHECKED {destination} proof={content.cid(block)} property={prop} "
          f"runtime_sha256={sha256(code).hexdigest()}")
    wallet = [s.removeprefix("wallet:") for s in scalars if s.startswith("wallet:")]
    target = str(path) if len(wallet) == len(scalars) else "ADDRESS"
    flags = [arg for name in wallet for arg in ("--input", f"{name}=VALUE")]
    # A check finds this proof by itself in the current directory.
    flags += [] if destination.parent.resolve() == Path.cwd() else ["--proof", str(destination)]
    print("Get the verdict with")
    print(shlex.join(["ethotype", "check", ref, target, *flags]))
