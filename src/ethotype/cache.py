"""Private files under the user's cache directory. Losing them only costs time."""
import os
from pathlib import Path
import stat
import tempfile

MAX_BLOCKS = 64 << 20


def directory(name):
    """None if caching is off or someone else could change the folder."""
    if os.environ.get("ETHOTYPE_NO_CACHE") == "1":
        return None
    base = Path(os.environ.get("XDG_CACHE_HOME", ""))
    if not base.is_absolute():
        base = Path.home() / ".cache"
    root = base / "ethotype" / name
    if root.is_symlink() or root.parent.is_symlink():
        return None
    if root.exists():
        info = root.stat()
        if info.st_uid != os.getuid() or info.st_mode & 0o077:
            return None
    return root


def write(root, filename, data):
    """One atomic file per item. Concurrent commands never see a partial one."""
    # The mode applies to the last folder only. ~/.cache must not be open to others
    # either, or lean/modules.py refuses to keep anything in it.
    for folder in (root.parent.parent, root.parent, root):
        folder.mkdir(mode=0o700, parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root) as work:
        staged = Path(work) / "record"
        staged.write_bytes(data)
        staged.replace(root / filename)


def load_block(key, limit):
    """Return unverified bytes. The caller must check them against the CID."""
    try:
        root = directory("blocks")
        if root is None:
            return None
        with open(os.open(root / key, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as stream:
            info = os.fstat(stream.fileno())
            return stream.read(limit + 1) if stat.S_ISREG(info.st_mode) and info.st_size <= limit else None
    except (OSError, RuntimeError):
        return None


def save_block(key, data):
    try:
        root = directory("blocks")
        if root is None:
            return
        write(root, key, data)
        _trim(root)
    except (OSError, RuntimeError):
        pass  # A full or read-only disk must not break a check.


def _trim(root):
    """Drop the oldest blocks once the folder is over its limit."""
    files = []
    with os.scandir(root) as entries:
        for entry in entries:
            if entry.is_file(follow_symlinks=False):
                info = entry.stat(follow_symlinks=False)
                files.append((info.st_mtime_ns, info.st_size, entry.path))
    total = sum(size for _, size, _ in files)
    for _, size, path in sorted(files):
        if total <= MAX_BLOCKS:
            break
        Path(path).unlink(missing_ok=True)
        total -= size
