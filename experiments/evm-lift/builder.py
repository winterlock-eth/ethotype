"""Compile trusted modules. Only the producer sees the account proofs."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
from hashlib import sha256
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORTABLE = HERE.parents[1] / "src/ethotype/lean"


def compiler(work, owner):
    libs = [work, *sorted((owner / ".lake/packages").glob("*/.lake/build/lib/lean")),
            owner / ".lake/build/lib/lean"]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)),
               ELAN_TOOLCHAIN=(owner / "lean-toolchain").read_text().strip())

    def lean(module, *, run=False):
        file = module.replace(".", "/")
        mode = ["--run"] if run else ["-o", file + ".olean"]
        result = subprocess.run(["lean", "-j1", "-s", "65536", *mode, file + ".lean"],
                                cwd=work, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = result.stdout
        if result.returncode or "sorry" in output:
            raise RuntimeError(f"{module} failed\n{output[-3000:]}")
        audits = (work / (file + ".lean")).read_text().count("#print axioms ")
        if audits:
            print(output.strip(), flush=True)
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            reports = re.findall(r"depends on axioms: \[([^\]]*)\]", output)
            if len(reports) != audits or any(set(row.split(", ")) - allowed for row in reports):
                raise ValueError(f"Review the axioms of {module}")

    return lean


def lift(work, blanc, name, code):
    namespace = "Blanc.Lift.Pcc" + name
    target = work / name
    target.mkdir()
    (target / "code.hex").write_text(code.hex())
    checker = target / "Check.lean"
    subprocess.run([sys.executable, "-IB", blanc / "scripts/lift/lift.py", "--blanc-root", blanc,
                    "--hex", target / "code.hex", "--sha256", sha256(code).hexdigest(),
                    "--namespace", namespace, "--cert-out", target / "Cert.lean",
                    "--check-out", checker, "--report-dir", target / "report"],
                   cwd=work, check=True, stdout=subprocess.DEVNULL)
    # Blanc uses its own namespace for the generated import. Keep generated
    # files out of the installed Blanc module tree.
    header, rest = checker.read_text().split("\n", 1)
    if header != f"import {namespace}.Cert":
        raise ValueError("Unexpected Blanc checker header")
    checker.write_text(f"import {name}.Cert\n{rest}")


def build(work, owner, lean, images=None):
    shutil.copyfile(HERE / "Model.lean", work / "Model.lean")
    shutil.copyfile(PORTABLE / "PccCodec.lean", work / "PccCodec.lean")
    (work / "Verifier").mkdir()
    shutil.copyfile(HERE / "Verifier/Replay.lean", work / "Verifier/Replay.lean")
    if images:
        for folder in ("Properties", "Proofs"):
            shutil.copytree(HERE / folder, work / folder, ignore=shutil.ignore_patterns("*.olean*"))
        for file in ("FirstPayment.lean", "Certificate.lean", "Verifier/Pack.lean"):
            shutil.copyfile(HERE / file, work / file)
        shutil.copyfile(PORTABLE / "PccPack.lean", work / "PccPack.lean")
        for name, code in images.items():
            lift(work, owner / ".lake/packages/blanc", name, code)

    # Compile local modules in import order. Pack and Replay are entry points.
    files = {".".join(p.relative_to(work).with_suffix("").parts): p for p in work.rglob("*.lean")
             if p.parent.name != "Verifier"}
    graph = TopologicalSorter()
    for module, path in files.items():
        imports = [line[7:].strip() for line in path.read_text().splitlines() if line.startswith("import ")]
        graph.add(module, *(i for i in imports if i in files))
    graph.prepare()
    with ThreadPoolExecutor(max_workers=3) as pool:
        running = {}
        while graph.is_active():
            for module in graph.get_ready():
                running[pool.submit(lean, module)] = module
            for done in wait(running, return_when=FIRST_COMPLETED).done:
                done.result()
                graph.done(running.pop(done))
    if images:
        for name, code in images.items():
            if (work / name / "verified.bin").read_bytes() != code:
                raise ValueError(f"Byte mismatch for {name}")
        lean("Verifier.Pack", run=True)
