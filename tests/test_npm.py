"""The npm launcher with a stand-in program, and the release tool without npm.
The launcher must never turn its own trouble into a verdict."""
from contextlib import redirect_stdout
from importlib.machinery import SourceFileLoader
from importlib.util import module_from_spec, spec_from_loader
import io
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import tarfile
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
LAUNCHER = ROOT / "npm/ethotype.cjs"
NODE = shutil.which("node")
TARGET = (f"{platform.system().lower()}-"
          f"{'arm64' if platform.machine() in ('arm64', 'aarch64') else 'x64'}")
STANDIN = """#!/bin/sh
case "$1" in
    exit) printf %s "$2" >&3; exit "$2" ;;
    broken) exit "$2" ;;
    lies) printf %s "$2" >&3; exit "$3" ;;
    args) shift; printf '[%s]' "$@"; printf 0 >&3 ;;
    env) printf %s "$PATH"; printf 0 >&3 ;;
    die) kill -"$2" $$ ;;
    wait) trap 'echo cleaned; printf 9 >&3; exit 9' "$2"; echo ready; while :; do sleep 0.05; done ;;
esac
"""


@unittest.skipUnless(NODE, "needs Node.js")
class Launcher(unittest.TestCase):
    def setUp(self):
        self.package = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve() / "node_modules/ethotype"
        self.platform = self.package / f"node_modules/ethotype-{TARGET}"
        self.program = self.platform / "bin/ethotype"
        self.program.parent.mkdir(parents=True)
        self.program.write_text(STANDIN)
        self.program.chmod(0o755)
        (self.platform / "package.json").write_text("{}")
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
        for args in (("broken", "0"), ("broken", "1"), ("broken", "64"), ("broken", "101"), ("lies", "2", "0"), ("lies", "0", "1")):
            status, out, err = self.run_it(*args)
            self.assertEqual((status, out), (2, ""))
            self.assertIn("ended unexpectedly", err)
        self.program.write_text("")  # Linux runs an empty file, macOS refuses.
        fails_with("Reinstall it")
        self.program.chmod(0o644)
        fails_with("Could not start Ethotype")
        self.program.unlink()
        fails_with("Could not start Ethotype")
        shutil.rmtree(self.platform)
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
        self.assertEqual(self.run_it("env", PATH="/first:/second")[1], "/first:/second")


class Release(unittest.TestCase):
    """publish() with npm, git and GitHub replaced. Nothing here can upload anything."""

    def setUp(self):
        loader = SourceFileLoader("npm_tool", str(ROOT / "tools/npm"))
        self.tool = module_from_spec(spec_from_loader("npm_tool", loader))
        loader.exec_module(self.tool)
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.tool.OUT = Path(temp.name)
        self.changes, self.published, self.uploads = "", set(), []
        self.tool.git = lambda *args: self.changes if args[0] == "status" else "c" * 40
        self.tool.tested = lambda: 1
        self.tool.visible = self.published.__contains__
        self.tool.subprocess = SimpleNamespace(run=self.npm)
        self.names = [*(f"-{target}" for target in self.tool.TARGETS), ""]
        for suffix in self.names:
            self.pack(suffix)

    def npm(self, command, **_):
        if command[1] == "publish":
            release = Path(command[2]).name.removeprefix("ethotype-").removesuffix(".tgz")
            self.uploads.append((release, command[-1]))
            self.published.add(f"ethotype@{release}")

    def pack(self, suffix, commit="c" * 40):
        data = json.dumps({"gitHead": commit}).encode()
        info = tarfile.TarInfo("package/package.json")
        info.size = len(data)
        with tarfile.open(self.tool.OUT / f"ethotype-{self.tool.version()}{suffix}.tgz", "w:gz") as tar:
            tar.addfile(info, io.BytesIO(data))

    def publish(self, tag=None):
        env = {k: v for k, v in os.environ.items() if k != "GITHUB_REF_NAME"} | ({"GITHUB_REF_NAME": tag} if tag else {})
        with patch.dict(os.environ, env, clear=True), redirect_stdout(io.StringIO()):
            self.tool.publish()

    def test_programs_come_before_the_command(self):
        release = self.tool.version()
        self.publish(f"v{release}")
        self.assertEqual(self.uploads, [*((f"{release}-{t}", t) for t in self.tool.TARGETS), (release, "latest")])
        self.publish(f"v{release}")
        self.assertEqual(len(self.uploads), 5, "A repeated release uploads nothing again")

    def test_refusals(self):
        for commit in ("d" * 40, "c" * 40 + "-changed", "unknown"):
            for suffix in (self.names[0], ""):
                self.pack(suffix, commit)
                with self.assertRaisesRegex(SystemExit, "another source"):
                    self.publish()
                self.pack(suffix)
        with self.assertRaisesRegex(SystemExit, "The tag is v9.9.9"):
            self.publish("v9.9.9")
        self.changes = " M README.md"
        with self.assertRaisesRegex(SystemExit, "uncommitted changes"):
            self.publish()
        self.changes = ""
        (self.tool.OUT / f"ethotype-{self.tool.version()}{self.names[2]}.tgz").unlink()
        with self.assertRaisesRegex(SystemExit, "is missing"):
            self.publish()
        self.assertEqual(self.uploads, [])


if __name__ == "__main__":
    unittest.main()
