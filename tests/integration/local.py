"""Private, temporary Kubo test network. No commands use the default IPFS repo."""
from contextlib import contextmanager, ExitStack
import json
import os
from pathlib import Path
import secrets
import shutil
import subprocess
import tempfile
import time
from unittest import SkipTest

HOME = Path.home()
PATH = os.pathsep.join([os.environ["PATH"], str(HOME / ".foundry/bin"), str(HOME / ".elan/bin")])


def run(*args, env, cwd=None, timeout=30):
    p = subprocess.run(args, env=env, cwd=cwd, capture_output=True, timeout=timeout)
    if p.returncode:
        raise RuntimeError(f"{args} failed ({p.returncode}): {p.stderr.decode(errors='replace')}")
    return p.stdout.decode().strip()


@contextmanager
def daemon(command, cwd, env, marker):
    """Wait for startup, then always stop our own process before removing files."""
    log = cwd / "daemon.log"
    with log.open("wb") as f:
        proc = subprocess.Popen(command, env=env, cwd=cwd, stdout=f, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 15
            while marker not in log.read_text():
                if proc.poll() is not None or time.monotonic() >= deadline:
                    raise RuntimeError(f"{command[0]} startup failed: {log.read_text()[-1500:]}")
                time.sleep(0.05)
            yield log
        finally:
            proc.terminate()
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


@contextmanager
def node(key):
    if not shutil.which("ipfs", path=PATH):
        raise SkipTest("Kubo unavailable")  # Ends a flow with an error and skips a unit test.
    with tempfile.TemporaryDirectory(prefix="ethotype-ipfs-") as home:
        repo = Path(home) / "repo"
        env = dict(PATH=PATH, HOME=home, IPFS_PATH=str(repo), LIBP2P_FORCE_PNET="1",
                   LIBP2P_TCP_MUX="false", ELAN_HOME=os.environ.get("ELAN_HOME", str(HOME / ".elan")))
        run("ipfs", "init", "--profile=test", env=env, cwd=Path(home))
        # Fail before startup if the Kubo test profile ever stops isolating its network.
        cfg = json.loads((repo / "config").read_text())
        local = "/ip4/127.0.0.1/tcp/0"
        if (cfg["Bootstrap"] != [] or cfg["AutoConf"]["Enabled"] or
                cfg["Discovery"]["MDNS"]["Enabled"] or cfg["Routing"]["DelegatedRouters"] != [] or
                cfg["Ipns"]["DelegatedPublishers"] != [] or cfg["Addresses"]["Swarm"] != [local] or
                any(cfg["Addresses"][x] != local for x in ("Gateway", "API"))):
            raise RuntimeError("expected an isolated Kubo test profile")
        (repo / "swarm.key").write_text(key)
        with daemon(["ipfs", "daemon", "--routing=dhtserver"], Path(home), env, "Daemon is ready"):
            yield env


@contextmanager
def swarm(publishers=1, *, indexes=True):
    # Independent identities and blockstores. Only the ephemeral network secret is common.
    key = "/key/swarm/psk/1.0.0/\n/base16/\n" + secrets.token_hex(32) + "\n"
    with ExitStack() as stack:
        nodes = [stack.enter_context(node(key)) for _ in range(publishers + 1)]
        peers = [json.loads(run("ipfs", "id", env=env)) for env in nodes]
        for n, env in enumerate(nodes):
            for peer in peers[:n]:
                run("ipfs", "swarm", "connect", peer["Addresses"][0], env=env)
        if indexes:
            # Exchange only the stable public names, before any proof exists.
            cli = Path(__file__).resolve().parents[2] / "src/ethotype/__main__.py"
            for env in nodes[:-1]:
                env["ETHOTYPE_PUBLISH_INDEX"] = run(cli, "init", "--index", env=env, cwd=env["HOME"])
            names = ",".join(env["ETHOTYPE_PUBLISH_INDEX"] for env in nodes[:-1])
            for env in nodes:
                env["ETHOTYPE_INDEXES"] = names
        yield tuple(nodes)
