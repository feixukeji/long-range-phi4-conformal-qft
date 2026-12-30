"""Compile the QFT library and audit its declarations using prebuilt dependencies."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import time


def project():
    files = [Path("ConformalQFT.lean"), *sorted(Path("ConformalQFT").rglob("*.lean"))]
    sources = {".".join(f.with_suffix("").parts): f for f in files}
    pattern = re.compile(r"^\s*(?:public |private )?import\s+(ConformalQFT[.\w]*)", re.M)
    graph = {m: pattern.findall(f.read_text(encoding="utf-8")) for m, f in sources.items()}
    pending = ["ConformalQFT"]
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(graph[name])
    if seen != set(sources):
        raise SystemExit(f"Modules missing from ConformalQFT.lean: {sorted(set(sources)-seen)}")
    return sources, TopologicalSorter(graph)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=1, help="maximum number of single-threaded Lean processes")
    parser.add_argument("--phi4-lib", type=Path, help="directory containing the compiled ConformalPhi4 library")
    parser.add_argument("--audit-only", action="store_true", help="audit an existing build")
    args = parser.parse_args()
    os.chdir(Path(__file__).resolve().parent)
    lib = Path(".lake/build/lib/lean")
    dep = args.phi4_lib or (Path("phi4" if Path("phi4").is_dir() else "../lean") / lib)
    packages = sorted(Path(".lake/packages").glob("*/.lake/build/lib/lean"))
    if not any((p / "Mathlib").is_dir() for p in packages):
        raise SystemExit("Precompiled Mathlib required in .lake/packages")
    if not (dep / "ConformalPhi4/MainTheorem.olean").is_file():
        raise SystemExit(f"Precompiled ConformalPhi4 required in {dep}")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib, dep, *packages])))
    lean = ["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    sources, order = project()

    def compile_one(name):
        src = sources[name]
        out = lib / src.with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run([*lean, "-o", out, src], env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()

    if not args.audit_only:
        start = time.monotonic()
        order.prepare()
        pending = {}
        with ThreadPoolExecutor(args.j) as pool:
            while order.is_active():
                for name in order.get_ready():
                    pending[pool.submit(compile_one, name)] = name
                for task in wait(pending, return_when=FIRST_COMPLETED).done:
                    name = pending.pop(task)
                    try:
                        task.result()
                    except Exception:
                        for other in pending:
                            other.cancel()
                        raise
                    print("Built", name, flush=True)
                    order.done(name)
        print(f"Compiled {len(sources)} modules in {time.monotonic()-start:.2f} s.", flush=True)
    start = time.monotonic()
    env["QFT_MODULE_COUNT"] = str(len(sources))
    subprocess.run([*lean, "Axioms.lean"], env=env, check=True)
    print(f"Audit completed in {time.monotonic()-start:.2f} s.")


if __name__ == "__main__":
    main()
