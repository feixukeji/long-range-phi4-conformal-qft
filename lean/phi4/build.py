"""Compile this library with bounded parallelism and precompiled dependencies."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess


def build(jobs):
    # Use only this checkout and the pinned packages, even if LEAN_PATH was set.
    lib = Path(".lake/build/lib/lean")
    packages = sorted(Path(".lake/packages").glob("*/.lake/build/lib/lean"))
    if not any((path / "Mathlib").is_dir() for path in packages):
        raise SystemExit("Precompiled Mathlib required in .lake/packages")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib, *packages])))
    files = [Path("ConformalPhi4.lean"), *sorted(Path("ConformalPhi4").rglob("*.lean"))]
    modules = {".".join(p.with_suffix("").parts): p for p in files}
    imports = re.compile(r"^\s*(?:public |private )?import\s+(ConformalPhi4[.\w]*)", re.M)
    order = TopologicalSorter()
    for name, path in modules.items():
        deps = imports.findall(path.read_text(encoding="utf-8"))
        for dep in deps:
            if dep not in modules:
                raise SystemExit(f"{path}: missing module {dep}")
        order.add(name, *deps)
    order.prepare()

    def compile_one(name):
        source = modules[name]
        dest = lib / source.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run(
            ["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
             "-o", dest, source],
            env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()

    pending = {}
    with ThreadPoolExecutor(jobs) as pool:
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
    print(f"Compiled {len(files)} modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", type=int, default=1, help="number of concurrent lean -j1 processes")
    options = parser.parse_args()
    os.chdir(Path(__file__).resolve().parent)
    build(options.j)
