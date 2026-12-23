"""List every standard library module that Ethotype can reach, also from inside functions and optional imports.

Runs in the Python that will be shipped. The build copies only these modules.
"""
import ast
from pathlib import Path
import sys

# Loaded by the interpreter itself or by compiled modules, where no import statement shows it.
IMPLICIT = ("_colorize", "_strptime", "_sitebuiltins", "codecs", "collections.abc", "contextlib", "copyreg", "encodings",
            "functools", "importlib.util", "io", "json.decoder", "linecache", "locale", "numbers", "operator", "os",
            "reprlib", "runpy", "site", "stat", "threading", "traceback", "types", "warnings", "weakref")
# Interactive, test and packaging tools that other modules mention but a command never starts.
NEVER = {"_pyrepl", "asyncio", "bdb", "cmd", "code", "ctypes", "curses", "dbm", "doctest", "ensurepip", "idlelib",
         "multiprocessing", "optparse", "pdb", "pip", "pydoc", "pydoc_data", "readline", "sqlite3", "test", "tkinter",
         "turtle", "unittest", "venv", "webbrowser", "xml", "xmlrpc"}

root = Path(sys.argv[1]).resolve()
lean = root / "ethotype/lean"
library = [Path(path) for path in sys.path if Path(path).is_dir()]


def imports(file, package):
    for node in ast.walk(ast.parse(file.read_bytes())):
        if isinstance(node, ast.Import):
            yield from (alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            base = package[:len(package) - node.level + 1] if node.level else ()
            module = ".".join([*base, *filter(None, [node.module])])
            if module:
                yield module
            # An imported name can be a submodule. Unknown names do no harm.
            yield from (".".join(filter(None, [module, alias.name])) for alias in node.names if alias.name != "*")


found, queue = set(), list(IMPLICIT)
# Any text encoding may be needed for the user's terminal, and "idna" for every host name.
queue += [f"encodings.{file.stem}" for path in library for file in path.glob("encodings/*.py")]
for file in [*root.glob("ethotype/**/*.py"), lean / "export"]:
    queue += imports(file, file.relative_to(root).parent.parts)
while queue:
    name = queue.pop()
    parts = tuple(name.split("."))
    if name in found or parts[0] in NEVER or parts[0] == "ethotype":
        continue
    found.add(name)
    if len(parts) > 1:
        queue.append(".".join(parts[:-1]))
    for path in library:
        module, package = path.joinpath(*parts).with_suffix(".py"), path.joinpath(*parts, "__init__.py")
        if module.is_file():
            queue += imports(module, parts[:-1])
        if package.is_file():
            queue += imports(package, parts)
# Names without a file here may exist on another platform, such as _scproxy on macOS.
print(*sorted(found), sep="\n")
