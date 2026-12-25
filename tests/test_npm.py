"""The npm launcher with a stand-in program, and the release tool without npm.
The launcher must never turn its own trouble into a verdict."""
from contextlib import redirect_stderr, redirect_stdout
from importlib.machinery import SourceFileLoader
from importlib.util import module_from_spec, spec_from_loader
import io
import json
import os
from pathlib import Path
import platform
import re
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
        self.tool.subprocess = SimpleNamespace(run=self.npm, PIPE=subprocess.PIPE)
        self.names = [*(f"-{target}" for target in self.tool.TARGETS), ""]
        for suffix in self.names:
            self.pack(suffix)

    def npm(self, command, **_):
        if command[1] == "publish":
            release = Path(command[2]).name.removeprefix("ethotype-").removesuffix(".tgz")
            self.uploads.append((release, command[-1]))
            self.published.add(f"ethotype@{release}")
        return SimpleNamespace(returncode=0, stderr="")

    def pack(self, suffix, commit="c" * 40):
        data = json.dumps({"gitHead": commit}).encode()
        info = tarfile.TarInfo("package/package.json")
        info.size = len(data)
        with tarfile.open(self.tool.OUT / f"ethotype-{self.tool.version()}{suffix}.tgz", "w:gz") as tar:
            tar.addfile(info, io.BytesIO(data))

    def publish(self, tag=None, **more):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GITHUB_")} | ({"GITHUB_REF_NAME": tag} if tag else {})
        self.out, self.log = io.StringIO(), io.StringIO()
        with patch.dict(os.environ, env | more, clear=True), redirect_stdout(self.out), redirect_stderr(self.log):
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

    def test_the_page_links_into_its_own_release(self):
        """The page of a package has no files beside it, so its links name the repository at the release."""
        page, base = self.tool.page, "https://github.com/winterlock-eth/ethotype/blob/v9.9.9/"
        text = page((ROOT / "README.md").read_text(), "9.9.9")
        targets = re.findall(r"\]\(([^)\s]+)\)", text)
        self.assertIn(base + "docs/install.md", targets)
        self.assertIn(base + "LICENSE", targets)
        self.assertEqual([t for t in targets if not t.startswith(("https://", "#"))], [])
        self.assertEqual([t for t in targets if "/blob/main/" in t or "/blob/HEAD/" in t], [])
        own = [t for t in targets if t.startswith(base)]
        self.assertEqual([t for t in own if not (ROOT / t[len(base):].partition("#")[0]).exists()], [])
        self.assertNotIn("cargo build", text, "Building the program is for contributors, not for the npm page")
        self.assertEqual(page("[a](docs/README.md#x) [b](#here) [c](mailto:a@b.example) ![d](docs/README.md)", "9.9.9"),
                         f"[a]({base}docs/README.md#x) [b](#here) [c](mailto:a@b.example) "
                         f"![d]({base.replace('/blob/', '/raw/')}docs/README.md)")
        code = "`[a](docs/README.md)` and `f[i](x)`\n```sh\necho '[a](docs/README.md)' handlers[name](event)\n```\n"
        self.assertEqual(page(code, "9.9.9"), code, "Code is no link")
        with self.assertRaisesRegex(SystemExit, "does not exist"):
            page("[gone](docs/no-such-file.md)", "9.9.9")
        for other in ('[a](docs/README.md "title")', "[a](docs/a(b).md)", "[a][b]\n\n[b]: docs/README.md\n",
                      '<a href="docs/README.md">a</a>', "<img src='docs/a.png'>"):
            with self.assertRaisesRegex(SystemExit, "cannot rewrite", msg=other):
                page(other, "9.9.9")
        fine = '[a](https://example.org "title") <a href="https://example.org">a</a>\n\n[b]: https://example.org\n'
        self.assertEqual(page(fine, "9.9.9"), fine)

    def refused(self, errors, **env):
        """Publish with a stand-in for npm that prints these lines and fails."""
        self.tool.subprocess = subprocess
        with tempfile.TemporaryDirectory() as folder:
            Path(folder, "errors").write_text(errors, newline="")
            Path(folder, "npm").write_text(f"#!/bin/sh\necho \"$@\" >> '{folder}/calls'\n[ $1 != publish ] || {{ cat '{folder}/errors' >&2; exit 1; }}\n")
            Path(folder, "npm").chmod(0o755)
            with self.assertRaisesRegex(SystemExit, "^Not published. npm refused ethotype@"):
                self.publish(PATH=f"{folder}:{os.environ['PATH']}", **env)
            return Path(folder, "calls").read_text().splitlines()

    def test_the_reason_of_npm_is_public(self):
        first = f"{self.tool.version()}{self.names[0]}"
        errors = ("npm notice Publishing with token npm_SECRET\nnpm error code E404\nnpm error syscall x\r\n"
                  "npm error 404 Not Found - PUT https://registry.npmjs.org/ethotype - 100% \u2028::error::odd\n"
                  "npm error 404 NODE_AUTH_TOKEN=npm_SECRET\nnpm error A complete log is in /home/runner\n")
        calls = self.refused(errors, GITHUB_ACTIONS="true", tag=f"v{self.tool.version()}")
        self.assertEqual(len(calls), 1, "Nothing else is uploaded after a refusal")
        lines = self.out.getvalue().splitlines()
        self.assertEqual(self.log.getvalue().replace("\r", ""), errors.replace("\r", ""), "The log keeps everything")
        self.assertEqual(lines[0], f"::error::npm refused ethotype@{first}. Is this workflow a trusted publisher of the package on "
                         "npmjs.com? npm error code E404 npm error 404 Not Found - PUT https://registry.npmjs.org/ethotype - 100%25 ")
        self.assertNotIn("SECRET", self.out.getvalue())
        with patch.dict(os.environ, GITHUB_ACTIONS="true"), redirect_stdout(io.StringIO()) as out:
            self.tool.annotate("a%\r\nb", "npm")
        self.assertEqual(out.getvalue(), "::error title=npm::a%25%0D%0Ab\n")
        # Without a reason, and on a machine of one's own.
        self.refused("Segmentation fault, TOKEN=SECRET\n", GITHUB_ACTIONS="true", tag=f"v{self.tool.version()}")
        self.assertTrue(self.out.getvalue().endswith("on npmjs.com?\n") and "SECRET" not in self.out.getvalue())
        self.refused("npm error code E404\n")
        self.assertEqual(self.out.getvalue(), "")


if __name__ == "__main__":
    unittest.main()
