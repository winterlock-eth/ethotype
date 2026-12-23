"""Stage the installed Lean modules in a new private working directory."""
import fcntl
import functools
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = (ROOT / "Bytecode.lean", ROOT / "ExitModel.lean", ROOT / "PccCodec.lean",
           ROOT / "Predicate.lean", ROOT / "PccModel.lean", ROOT / "Verify.lean")
FILES = tuple(src.stem + ".olean" for src in SOURCES)


def key():
    digest = sha256(b"ethotype-local-modules-v1")
    for path in (ROOT / "lean-toolchain", *SOURCES):
        digest.update(sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def compile_into(out, env):
    for src, name in zip(SOURCES, FILES, strict=True):
        subprocess.run(["lean", "-j1", "-s", "65536", "-o", out / name, src],
                       cwd=src.parent, env=dict(env, LEAN_PATH=str(out), MIMALLOC_ALLOW_THP="0"),
                       stdout=sys.stderr, check=True)


@functools.cache
def refuse(reason):
    """Say it once, however many proofs a command checks."""
    print(f"Lean models are not cached, which slows down every check. {reason}", file=sys.stderr, flush=True)


def private_cache():
    if os.environ.get("ETHOTYPE_NO_CACHE") == "1":
        return None
    try:
        home = Path.home()
        base = home / ".cache"
        root = base / "ethotype-lean"
        for directory in (home, base, root):
            if directory != home:
                directory.mkdir(mode=0o700, exist_ok=True)
            st = directory.lstat()
            if directory.is_symlink() or not directory.is_dir():
                return refuse(f"{directory} is not a plain directory.")
            if st.st_uid != os.getuid():
                return refuse(f"{directory} belongs to another user.")
            if st.st_mode & (0o077 if directory == root else 0o022):
                return refuse(f"{directory} is open to other users (mode {st.st_mode & 0o777:o}).")
        return root
    except (OSError, RuntimeError) as err:
        return refuse(str(err))


def stage(work, env):
    """Reuse only installed modules. No user sources, statements or verdicts enter the cache."""
    cache = private_cache()
    if cache is None:
        return compile_into(work, env)
    try:
        folder = cache / key()
        # A concurrent first run waits for the same compilation. No partial
        # directory becomes visible, even if a compiler process is interrupted.
        with (cache / ".lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if not folder.exists():
                print("Preparing the installed Lean models for first use…", file=sys.stderr, flush=True)
                with tempfile.TemporaryDirectory(dir=cache) as tmp:
                    built = Path(tmp)
                    compile_into(built, env)
                    if folder.name != key():
                        raise ValueError("Installed model changed during compilation")
                    sums = [sha256((built / name).read_bytes()).hexdigest() for name in FILES]
                    (built / "digests").write_text("\n".join(sums))
                    built.rename(folder)
            if folder.is_symlink() or folder.stat().st_uid != os.getuid() or folder.stat().st_mode & 0o077:
                raise OSError("Untrusted cache directory")
            sums = (folder / "digests").read_text().splitlines()
            if len(sums) != len(FILES):
                raise OSError("Incomplete Lean module cache")
            for name, digest in zip(FILES, sums, strict=True):
                source = folder / name
                if source.is_symlink() or not source.is_file():
                    raise OSError("Invalid module file")
                data = source.read_bytes()
                if sha256(data).hexdigest() != digest:
                    raise OSError("Damaged module file")
                (work / name).write_bytes(data)
    except (OSError, UnicodeError) as err:
        # A missing or unreadable cache must never prevent offline use.
        refuse(str(err))
        compile_into(work, env)


if __name__ == "__main__":
    try:
        stage(Path(sys.argv[1]).resolve(), os.environ)
    except (OSError, ValueError, subprocess.CalledProcessError) as err:
        sys.exit(f"Could not prepare Lean modules. {err}")
