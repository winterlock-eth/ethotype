"""The npm launcher with a stand-in runtime. It must never turn its own trouble into a verdict."""
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import tempfile
import time
import unittest

LAUNCHER = Path(__file__).resolve().parents[1] / "npm/ethotype.cjs"
NODE = shutil.which("node")
TARGET = (f"{platform.system().lower()}-"
          f"{'arm64' if platform.machine() in ('arm64', 'aarch64') else 'x64'}")
# Called like the real program: -IB .../__main__.py ARGUMENTS
STANDIN = """#!/bin/sh
shift 2
case "$1" in
    exit) printf %s "$2" >&3; exit "$2" ;;
    broken) exit "$2" ;;
    lies) printf %s "$2" >&3; exit "$3" ;;
    args) shift; printf '[%s]' "$@"; printf 0 >&3 ;;
    env) printf '%s|%s' "$PATH" "$SSL_CERT_FILE"; printf 0 >&3 ;;
    die) kill -"$2" $$ ;;
    wait) trap 'echo cleaned; exit 9' "$2"; echo ready; while :; do sleep 0.05; done ;;
esac
"""


@unittest.skipUnless(NODE, "needs Node.js")
class Launcher(unittest.TestCase):
    def setUp(self):
        self.package = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve() / "node_modules/ethotype"
        self.runtime = self.package / f"node_modules/ethotype-{TARGET}"
        self.python = self.runtime / "python/bin/python3.14"
        self.python.parent.mkdir(parents=True)
        self.python.write_text(STANDIN)
        self.python.chmod(0o755)
        (self.runtime / "package.json").write_text("{}")
        (self.package / "bin").mkdir()
        shutil.copy2(LAUNCHER, self.package / "bin/ethotype.cjs")
        self.manifest(f"ethotype-{TARGET}")

    def manifest(self, *names):
        (self.package / "package.json").write_text(json.dumps({"optionalDependencies": dict.fromkeys(names, "x")}))

    def start(self, *args, **env):
        return subprocess.Popen([NODE, self.package / "bin/ethotype.cjs", *args], env=os.environ | env,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

    def run_it(self, *args, **env):
        process = self.start(*args, **env)
        out, err = process.communicate(timeout=30)
        return process.returncode, out, err

    def test_status_and_arguments_pass_through(self):
        for status in (0, 1, 2, 64, 130):
            self.assertEqual(self.run_it("exit", str(status)), (status, "", ""))
        self.assertEqual(self.run_it("args", "a b", "", "$HOME", "é")[1], "[a b][][$HOME][é]")

    def test_launcher_trouble_is_unknown(self):
        def fails_with(text):
            status, out, err = self.run_it("exit", "0")
            self.assertEqual((status, out), (2, ""))
            self.assertIn(text, err)
        for args in (("broken", "0"), ("broken", "1"), ("broken", "127"), ("lies", "2", "0"), ("lies", "0", "1")):
            status, out, err = self.run_it(*args)
            self.assertEqual((status, out), (2, ""))
            self.assertIn("ended unexpectedly", err)
        self.python.write_text("")  # Linux runs an empty file, macOS refuses.
        fails_with("Reinstall it")
        self.python.chmod(0o644)
        fails_with("Could not start Ethotype")
        self.python.unlink()
        fails_with("Could not start Ethotype")
        shutil.rmtree(self.runtime)
        fails_with("Reinstall")
        self.manifest("ethotype-other-cpu")
        fails_with("does not support")
        (self.package / "package.json").write_text("not JSON")
        fails_with("ERROR")

    def test_signals(self):
        for name in ("TERM", "KILL", "SEGV"):
            self.assertEqual(self.run_it("die", name)[0], -getattr(signal, f"SIG{name}"))
        for name in ("TERM", "HUP", "INT"):
            process = self.start("wait", name)
            self.assertEqual(process.stdout.readline(), "ready\n")
            sent = time.monotonic()
            process.send_signal(getattr(signal, f"SIG{name}"))
            self.assertEqual(process.communicate(timeout=30)[0], "cleaned\n")
            self.assertEqual(process.returncode, 9)
            # Ctrl-C normally reaches the child from the terminal. Give it time to clean up first.
            self.assertEqual(time.monotonic() - sent > 0.8, name == "INT")

    def test_environment(self):
        path, _, certificates = self.run_it("env", PATH="/first:/second", SSL_CERT_FILE="/mine.pem")[1].partition("|")
        self.assertEqual(path, "/first:/second")
        self.assertEqual(certificates, "/mine.pem")


if __name__ == "__main__":
    unittest.main()
