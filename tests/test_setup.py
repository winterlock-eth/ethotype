"""Set up in a disposable home without touching the user's Elan state or manual pages."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from ethotype import identity

CLI = identity.ROOT / "__main__.py"
PIN = (identity.ROOT / "lean/lean-toolchain").read_text().strip()
STANDIN = {
    "elan": '#!/bin/sh\nset -eu\n[ "$1 $2 $4 $5" = "run --install lean --version" ]\n'
            'bin="$ELAN_HOME/toolchains/$(echo "$3" | sed "s|/|--|;s|:|---|")/bin"\n'
            'mkdir -p "$bin"\ncp "$ELAN_HOME/bin/lean" "$bin/lean"\n',
    "lean": '#!/bin/sh\nwhile [ "$1" != -o ]; do shift; done\necho compiled > "$2"\n',
}


class Setup(unittest.TestCase):
    def setUp(self):
        self.home = Path(self.enterContext(tempfile.TemporaryDirectory())) / "new home"
        self.bin = self.home / ".elan/bin"
        self.bin.mkdir(parents=True)
        self.page = self.home / ".local/share/man/man1/ethotype.1"
        self.env = {"HOME": str(self.home), "ELAN_HOME": str(self.bin.parent),
                    "PATH": os.pathsep.join([str(Path(sys.executable).parent), os.defpath])}

    def standins(self):
        for name, script in STANDIN.items():
            (self.bin / name).write_text(script)
            (self.bin / name).chmod(0o755)

    def run_cli(self, *args, **env):
        return subprocess.run([CLI, *args], cwd=self.home, env=self.env | env, capture_output=True, text=True, timeout=60)

    def test_installs_and_can_run_again(self):
        self.standins()
        first = self.run_cli("setup")
        self.assertEqual(first.returncode, 0, first.stderr)
        self.assertIn("ethotype help tutorial", first.stdout)
        self.assertTrue((self.bin.parent / "toolchains" / PIN.replace("/", "--").replace(":", "---") / "bin/lean").exists())
        self.assertIn(".SH EXIT STATUS", self.page.read_text())
        before = self.page.stat().st_ino
        self.assertEqual(self.run_cli("setup").returncode, 0)
        self.assertEqual(self.page.stat().st_ino, before)

    def test_missing_elan_and_missing_lean_say_what_to_do(self):
        result = self.run_cli("setup")
        self.assertEqual((result.returncode, result.stdout), (2, ""))
        self.assertIn("https://lean-lang.org/install/", result.stderr)
        # An Elan proxy would download a toolchain in the middle of a check. Stop before that.
        self.standins()
        self.assertEqual(self.run_cli("init").returncode, 0)
        result = self.run_cli("build")
        self.assertEqual(result.returncode, 2)
        self.assertIn("Run ethotype setup", result.stderr)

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
