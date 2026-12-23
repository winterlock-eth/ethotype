"""Set up in a disposable home without touching the user's Elan state or manual pages."""
from hashlib import sha256
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
from threading import Thread
import unittest

from ethotype import identity

CLI = identity.ROOT / "__main__.py"
PIN = (identity.ROOT / "lean/lean-toolchain").read_text().strip()
STANDIN = {
    "elan": '#!/bin/sh\nset -eu\n[ "$1 $2 $4 $5" = "run --install lean --version" ]\n'
            'bin="$ELAN_HOME/toolchains/$(echo "$3" | sed "s|/|--|;s|:|---|")/bin"\n'
            'mkdir -p "$bin"\ncp "$ELAN_HOME/bin/lean" "$bin/lean"\n',
    "lean": '#!/bin/sh\n[ "$1" = --version ] && exit\nwhile [ $# -gt 0 ] && [ "$1" != -o ]; do shift; done\n[ $# -gt 1 ] || exit 1\necho compiled > "$2"\n',
}
# The real command, with other archives than the official ones. No test downloads 600 MB.
PATCHED = """
import json, os, sys
sys.path.insert(0, sys.argv.pop(1))
from ethotype import cli, toolchain
toolchain.RELEASE, name, digest = json.loads(sys.argv.pop(1))
toolchain.ARCHIVES = {(os.uname().sysname, os.uname().machine): (name, digest)} if name else {}
sys.argv[0] = "ethotype"
sys.exit(cli.run())
"""


class Setup(unittest.TestCase):
    def setUp(self):
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory())) / "new home"
        self.bin = self.home / ".elan/bin"
        self.bin.mkdir(parents=True)
        self.elan = self.bin.parent / "toolchains" / PIN.replace("/", "--").replace(":", "---")
        self.page = self.home / ".local/share/man/man1/ethotype.1"
        self.env = {"HOME": str(self.home), "ELAN_HOME": str(self.bin.parent),
                    "PATH": os.pathsep.join([str(Path(sys.executable).parent), os.defpath])}

    def standins(self):
        for name, script in STANDIN.items():
            (self.bin / name).write_text(script)
            (self.bin / name).chmod(0o755)

    def run_cli(self, *args, archive=("", "", ""), **env):
        command = [sys.executable, "-ISB", "-c", PATCHED, identity.ROOT.parent, json.dumps(archive)]
        return subprocess.run([*command, *args], cwd=self.home, env=self.env | env, capture_output=True, text=True, timeout=60)

    UNUSED = ("bin/lake", "bin/clang", "lib/libLLVM.so.23.1", "lib/lean/libLean.a", "lib/lean/Init/Core.ilean",
              "lib/lean/Lake/Main.olean", "lib/lean/Lean/Server/Watchdog.olean", "lib/glibc/libc.so", "src/lean/Init.lean")

    def release(self):
        """A small Lean release on a local server. Returns its address, name and checksum."""
        served = self.home / "served"
        (served / "lean-x/bin").mkdir(parents=True)
        (served / "lean-x/bin/lean").write_text(STANDIN["lean"])
        (served / "lean-x/bin/lean").chmod(0o755)
        for name in ("lib/lean/Init/Core.olean", "lib/lean/Lean/Environment.olean.private", "lib/lean/libleanshared.so",
                     "LICENSE", *self.UNUSED):
            (served / "lean-x" / name).parent.mkdir(parents=True, exist_ok=True)
            (served / "lean-x" / name).write_text(name)
        with tarfile.open(served / "lean.tar.zst", "w:zst") as tar:
            tar.add(served / "lean-x", "lean-x")

        class Quiet(SimpleHTTPRequestHandler):
            def log_message(self, *args):
                pass

        server = ThreadingHTTPServer(("127.0.0.1", 0), lambda *args: Quiet(*args, directory=str(served)))
        Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        digest = sha256((served / "lean.tar.zst").read_bytes()).hexdigest()
        return f"http://127.0.0.1:{server.server_port}/", "lean.tar.zst", digest

    @unittest.skipIf(sys.version_info < (3, 14), "this Python cannot unpack the official archive")
    def test_installs_the_checked_release_without_elan(self):
        address, name, digest = self.release()
        folder = self.home / ".local/share/ethotype"
        for wrong in ((address, name, "0" * 64), (address, "missing", digest)):
            result = self.run_cli("setup", archive=wrong)
            self.assertEqual((result.returncode, result.stdout), (2, ""), result.stderr)
            self.assertEqual(list(folder.iterdir()), [])
        self.assertIn("404", result.stderr)
        # An existing Elan is not asked. It would not compare the checksum.
        (self.bin / "elan").write_text("#!/bin/sh\nexit 9\n")
        (self.bin / "elan").chmod(0o755)
        for _ in range(2):
            result = self.run_cli("setup", archive=(address, name, digest))
            self.assertEqual(result.returncode, 0, result.stderr)
        # Elan's own folder stays as it was, because other projects need complete toolchains there.
        self.assertEqual([p.name for p in self.bin.parent.iterdir()], ["bin"])
        [lean] = folder.iterdir()
        self.assertEqual(sorted(str(p.relative_to(lean)) for p in lean.rglob("*") if p.is_file()),
                         ["LICENSE", "bin/lean", "lib/lean/Init/Core.olean", "lib/lean/Lean/Environment.olean.private",
                          "lib/lean/libleanshared.so"])
        # A check finds this copy without the rest of the command, and a complete one from Elan comes first.
        rule = self.home / "rule.expr"
        rule.write_text("predicate-v1\nc Demo.Code\nc True\nl 0 1\n")
        for lean in (lean / "bin/lean", self.elan / "bin/lean"):
            lean.parent.mkdir(parents=True, exist_ok=True)
            lean.write_text(f'#!/bin/sh\ntouch "{self.home}/used-{lean.parts[-3]}"\n')
            lean.chmod(0o755)
            subprocess.run([identity.ROOT / "lean/check", "inspect", rule], env=self.env, capture_output=True)
            self.assertTrue((self.home / f"used-{lean.parts[-3]}").exists())

    def test_installs_and_can_run_again(self):
        self.standins()
        first = self.run_cli("setup")
        self.assertEqual(first.returncode, 0, first.stderr)
        self.assertIn("ethotype help tutorial", first.stdout)
        self.assertTrue((self.elan / "bin/lean").exists())
        self.assertIn(".SH EXIT STATUS", self.page.read_text())
        before = self.page.stat().st_ino
        self.assertEqual(self.run_cli("setup").returncode, 0)
        self.assertEqual(self.page.stat().st_ino, before)

    def test_missing_elan_and_missing_lean_say_what_to_do(self):
        result = self.run_cli("setup")
        self.assertEqual((result.returncode, result.stdout), (2, ""))
        self.assertIn("https://lean-lang.org/install/", result.stderr)

    def test_the_first_command_that_needs_lean_installs_it(self):
        self.assertEqual(self.run_cli("init").returncode, 0)
        self.assertEqual(self.run_cli("list", "--all").returncode, 0)
        result = self.run_cli("prove", "size-limit", "absent.hex")
        self.assertEqual(result.returncode, 2)
        self.assertIn("https://lean-lang.org/install/", result.stderr)
        self.standins()
        self.assertFalse(self.elan.exists())
        first = self.run_cli("build")
        self.assertIn("Installing it once", first.stderr)
        self.assertTrue((self.elan / "bin/lean").exists())
        self.assertTrue(self.page.exists())
        self.assertNotIn("Installing it once", self.run_cli("build").stderr)

    def test_keeps_an_unrelated_manual(self):
        self.standins()
        self.page.parent.mkdir(parents=True)
        self.page.write_text("Another manual")
        result = self.run_cli("setup")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("another program", result.stderr)
        self.assertEqual(self.page.read_text(), "Another manual")

    def test_settings_from_the_preview_still_apply(self):
        for env in ({"PCC_GATEWAYS": "http://insecure.test"},
                    {"PCC_GATEWAYS": "https://ok.test", "ETHOTYPE_GATEWAYS": "http://insecure.test"}):
            result = self.run_cli("fetch", "--raw", "bafkreihkbhph3d3m6fgwtyjolvisviliqn6lfjtm6xa25oephsfkfhjau4", **env)
            self.assertEqual(result.returncode, 2)
            self.assertIn("Use comma-separated HTTPS origins", result.stderr)
        # The new name wins over the old one, also for programs that import the package.
        for env, host in (({"PCC_GATEWAYS": "https://old.test"}, "old.test"),
                          ({"PCC_GATEWAYS": "https://old.test", "ETHOTYPE_GATEWAYS": "https://new.test"}, "new.test")):
            script = "import sys; sys.path.insert(0, sys.argv[1]); from ethotype import gateway; print(*gateway.origins())"
            output = subprocess.check_output([sys.executable, "-ISB", "-c", script, identity.ROOT.parent],
                                             env=self.env | env, text=True)
            self.assertEqual(output.strip(), host)

    def test_a_damaged_installation_is_never_a_verdict(self):
        copy = self.home / "copy/ethotype"
        shutil.copytree(identity.ROOT, copy, ignore=shutil.ignore_patterns("__pycache__"))
        for damaged in ("dnssec.py", "lean/lean-toolchain", "cli.py"):
            (copy / damaged).rename(self.home / "away")
            result = subprocess.run([copy / "__main__.py", "--version"], env=self.env, capture_output=True, text=True, timeout=60)
            self.assertEqual((result.returncode, result.stdout), (2, ""), damaged)
            self.assertIn("ERROR Ethotype could not finish", result.stderr)
            (self.home / "away").rename(copy / damaged)
        with open("/dev/full", "w") if os.path.exists("/dev/full") else open(os.devnull, "w") as full:
            result = subprocess.run([copy / "__main__.py", "help"], env=self.env, stdout=full, stderr=subprocess.PIPE, timeout=60)
            self.assertEqual(result.returncode, 2 if full.name == "/dev/full" else 0, result.stderr)

    def test_another_lean_on_path_never_runs(self):
        self.standins()
        other = self.home / "other"
        other.mkdir()
        (other / "lean").write_text(f'#!/bin/sh\ntouch "{self.home}/ran"\necho "Lean (version 4.22.0, x)"\necho PASS\n')
        (other / "lean").chmod(0o755)
        path = {"PATH": f"{other}{os.pathsep}{self.env['PATH']}"}
        self.assertEqual(self.run_cli("setup", **path).returncode, 0)
        rule, code, proof = (self.home / name for name in ("rule.expr", "code.hex", "proof.pcc"))
        rule.write_text("predicate-v1\nc Demo.Code\nc True\nl 0 1\n")
        code.write_text("00")
        proof.write_text("garbage")
        result = subprocess.run([identity.ROOT / "lean/check", "verify", rule, code, proof],
                                env=self.env | path, capture_output=True, text=True)
        self.assertNotIn("PASS", result.stdout)
        self.assertFalse((self.home / "ran").exists())
        # Without Elan, a lean of another version is not good enough either.
        shutil.rmtree(self.home / ".elan")
        result = self.run_cli("build", **path)
        self.assertEqual(result.returncode, 2, result.stdout)

    def test_startup_error_is_never_a_refutation(self):
        script = """
import sys
from pathlib import Path
sys.path.insert(0, sys.argv.pop(1))
from ethotype import cli
def missing(): raise RuntimeError("Could not determine home directory.")
Path.home = missing
sys.argv = ["ethotype", "check", "x/y", "--runtime", "z"]
sys.exit(cli.run())
"""
        env = {k: v for k, v in self.env.items() if k != "ELAN_HOME"}
        result = subprocess.run([sys.executable, "-ISB", "-c", script, identity.ROOT.parent], env=env,
                                cwd=self.home, capture_output=True, text=True)
        self.assertEqual(result.returncode, 2, result.stderr)
        self.assertTrue(result.stdout.startswith("UNKNOWN"), result.stdout)

    @unittest.skipUnless(Path("/dev/full").exists(), "/dev/full unavailable")
    def test_lost_output_is_never_a_refutation(self):
        Path(self.home / "x.hex").write_text("0x00")
        for args in (["check", "x/y", "x.hex"], ["list"], ["chek"], ["check", "size-limit", "absent"]):
            for lost in ("{} >/dev/full 2>&1", "{} >&- 2>&-", "{} >/dev/full 2>&-"):
                command = " ".join(["exec", lost.format(" ".join([f"'{sys.executable}' '{CLI}'", *args]))])
                for buffered in ("", "1"):
                    result = subprocess.run(["sh", "-c", command], cwd=self.home, timeout=60,
                                            env=self.env | {"PYTHONUNBUFFERED": buffered})
                    self.assertIn(result.returncode, (2, 64), (command, buffered))

    @unittest.skipUnless(shutil.which("man"), "man unavailable")
    def test_manual_is_readable(self):
        self.standins()
        self.run_cli("setup")
        env = dict(self.env, MANPATH=str(self.page.parent.parent), MANPAGER="cat", MANWIDTH="80")
        page = subprocess.run(["man", "1", "ethotype"], env=env, text=True, capture_output=True, check=True)
        self.assertEqual(page.stderr, "")
        self.assertIn("ethotype help tutorial", " ".join(page.stdout.split()))


if __name__ == "__main__":
    unittest.main()
