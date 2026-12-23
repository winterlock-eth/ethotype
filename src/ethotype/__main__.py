#!/usr/bin/env -S python3 -IB
"""Start the command from an installed package, python -m ethotype or a plain checkout."""
import sys

if sys.version_info < (3, 11):
    sys.exit("Ethotype needs Python 3.11 or later.")
if not __package__:
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ethotype.cli import run

if __name__ == "__main__":
    sys.exit(run())
