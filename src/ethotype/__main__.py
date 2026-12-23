#!/usr/bin/env -S python3 -IB
"""Start the command from an installed package, python -m ethotype or a plain checkout."""
import os
import sys


def _status():
    if sys.version_info < (3, 11):
        print("ERROR Ethotype needs Python 3.11 or later.", file=sys.stderr)
        return 2
    try:
        if not __package__:
            from pathlib import Path
            sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
        from ethotype.cli import run as command
        status = command()
        sys.stdout.flush()
        return status or 0
    except SystemExit as err:
        if err.code is None or isinstance(err.code, int):
            return err.code or 0
        print(err.code, file=sys.stderr)
    except KeyboardInterrupt:
        return 130
    except BaseException as err:
        # A damaged installation or lost output. Python itself would exit with 1.
        print(f"ERROR Ethotype could not finish. {type(err).__name__}: {err}", file=sys.stderr)
        # Do not let Python fail again on the same output while it shuts down.
        os.dup2(os.open(os.devnull, os.O_WRONLY), 1)
    return 2


def run():
    """Status 0 can mean PASS and 1 means FAIL, so everything unexpected must end with 2."""
    report = os.environ.pop("ETHOTYPE_STATUS_FD", None)
    try:
        status = _status()
        for stream in filter(None, (sys.stdout, sys.stderr)):
            stream.flush()
    except BaseException:
        # Not even the message could be written. Python would now end with 1, which means FAIL.
        null = os.open(os.devnull, os.O_WRONLY)
        os.dup2(null, 1)
        os.dup2(null, 2)
        status = 2
    if report == "3":
        # The npm launcher believes 0 or 1 only if it also hears it from here.
        try:
            os.write(3, str(status).encode())
        except OSError:
            pass
    return status


if __name__ == "__main__":
    sys.exit(run())
