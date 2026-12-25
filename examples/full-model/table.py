#!/usr/bin/env python3
"""Write one rule as a table over the published model, and let the checker read it back.

A published rule is one Lean term over the model. Its own definitions are written out in it.
It cannot declare a type of its own: no `structure`, no `inductive`. And it can name only
what the model or Lean's Init and Std declare, or definitions that unfold to that. This
script says early whether a rule fits, long before there is a proof.

  python3 table.py rules.QuietTransfer QuietTransfer
  python3 table.py rules.Some SomeRule storage:0 wallet:owner    a rule with two Nat inputs

It needs the folder that `export.py` wrote: the checker's modules and the text of the model.
The table goes to <export folder>/tables/<Name>.expr. Nothing else there is changed.

Environment: as for export.py.
"""
from pathlib import Path
import os
import subprocess
import sys

import build
import export


def main():
    if len(sys.argv) < 3:
        raise SystemExit(__doc__)
    module, name, inputs = sys.argv[1], sys.argv[2], sys.argv[3:]
    checker, model = export.OUT / "checker", export.OUT / "work" / "model.ndjson"
    if not model.exists() or not (checker / "Predicate.olean").exists():
        raise SystemExit(f"{export.OUT} has no export. Run export.py first, or name one in ETHOTYPE_FULL_MODEL_EXPORT")
    folder = export.OUT / "tables" / name
    folder.mkdir(parents=True, exist_ok=True)
    table = folder.parent / f"{name}.expr"
    table.unlink(missing_ok=True)
    environment = build.lean_environment()
    environment["LEAN_PATH"] = os.pathsep.join([str(folder), str(checker), environment["LEAN_PATH"]])
    # The program keeps its files in a home of its own. Lean stays the installed one: without this,
    # elan would look for its toolchains in the new home and download Lean again.
    environment.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    environment["HOME"] = str(export.OUT / "home")
    (folder / "Question.lean").write_text(f"import {module}\n")

    def lean(*arguments):
        done = subprocess.run(["lean", "-j1", "-s", "262144", *map(str, arguments)], cwd=folder, env=environment)
        if done.returncode:
            raise SystemExit(f"{name} is not a table over the model: Lean stopped with status {done.returncode}")

    lean("-o", folder / "Question.olean", "Question.lean")
    header = " ".join(["predicate-v1", *inputs])
    lean("--run", export.SOURCE / "lean" / "Prove.lean", "--large", model, *export.MODEL_LIMITS,
         "author", name, header, table)
    rows = table.read_bytes().split(b"\n")
    names = sorted({row[2:].split(b" ")[0].decode() for row in rows if row.startswith(b"c ")})
    print(f"{table}: {table.stat().st_size} bytes, {len(rows) - 2} rows, first line {rows[0].decode()!r}")
    print("names: " + " ".join(names))
    shown = subprocess.run([str(export.PROGRAM), "lean-check", "--large", str(model), "inspect", str(table)],
                           env=environment, text=True, stdout=subprocess.PIPE)
    if shown.returncode:
        raise SystemExit("the checker refuses the table")
    (folder.parent / f"{name}.txt").write_text(shown.stdout)
    print(f"the checker reads it. As it prints the rule: {folder.parent / (name + '.txt')}")


if __name__ == "__main__":
    main()
