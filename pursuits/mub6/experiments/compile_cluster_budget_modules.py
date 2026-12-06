"""Compile generated cluster-budget modules one by one and record receipts.

For every SeedAtlasClusterBudgetNNNN.lean listed in the generator manifest
(or every such file in the module directory), build a per-module setup.json
from the template setup (same import closure, name replaced), compile with
`lean -j1 -M4096 --setup ... -o ...`, and append a receipt row with the
real exit code, wall time, peak RSS, source and object SHA-256. The
modules' own `run_cmd` axiom audit fails the compile on any axiom outside
{propext, Classical.choice, Quot.sound}, so exit 0 implies the axiom check.

Runs sequentially (single writer per build tree). Invoke under the shared
pool (qatlib-env exec --cpu 1 --memory-mib 4096) for production runs; the
driver itself does not manage cgroups.

Receipt rows are written incrementally and the driver resumes: modules
whose object file already exists with a matching source SHA are reported
as done without recompiling.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

LEAN = Path(os.environ.get("LEAN_BIN", "~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")).expanduser()


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def module_name(path):
    return "QatlibOpenQuestions.OpenQuestions.MUB6." + Path(path).stem


def compile_one(lean_file, build_dir, setup_template, lean_bin):
    name = module_name(lean_file)
    setup = build_dir / (Path(lean_file).stem + ".setup.json")
    d = json.loads(Path(setup_template).read_text())
    d["name"] = name
    setup.write_text(json.dumps(d))
    olean = build_dir / (Path(lean_file).stem + ".olean")
    log = build_dir / (Path(lean_file).stem + ".log")
    cmd = [str(lean_bin), "-j1", "-M4096", "--setup", str(setup),
           "-o", str(olean), str(lean_file)]
    with open(log, "w") as lf:
        time_cmd = ["/usr/bin/time", "-f", "wall=%e peak_KiB=%M exit=%x"] + cmd
        proc = subprocess.run(time_cmd, stdout=lf, stderr=subprocess.STDOUT)
    text = log.read_text()
    m = re.search(r"wall=([\d.]+) peak_KiB=(\d+) exit=(\d+)", text)
    wall, peak, exit_code = (m.groups() if m else ("?", "?", str(proc.returncode)))
    axioms = re.search(r"bounds_passes' depends on axioms: \[(.*?)\]", text, re.S)
    axiom_list = [a.strip() for a in axioms.group(1).replace("\n", " ").split(",")] if axioms else None
    row = {
        "module": name,
        "source": str(lean_file),
        "source_sha256": sha(lean_file),
        "object": str(olean) if olean.exists() else None,
        "object_sha256": sha(olean) if olean.exists() else None,
        "wall_s": wall,
        "peak_KiB": peak,
        "exit": exit_code,
        "axioms": axiom_list,
        "log": str(log),
    }
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("module_dir", type=Path)
    ap.add_argument("build_dir", type=Path)
    ap.add_argument("setup_template", type=Path)
    ap.add_argument("receipt", type=Path)
    ap.add_argument("--limit", type=int, default=0,
                    help="compile at most N modules (0 = all)")
    a = ap.parse_args()
    a.build_dir.mkdir(parents=True, exist_ok=True)
    manifest = a.module_dir / "manifest.json"
    if manifest.exists():
        rows_src = [a.module_dir / r["module"] for r in json.loads(manifest.read_text())["rows"]
                    if r.get("passes")]
    else:
        rows_src = sorted(a.module_dir.glob("SeedAtlasClusterBudget*.lean"))
    done = {}
    if a.receipt.exists():
        for r in json.loads(a.receipt.read_text()).get("modules", []):
            done[r["module"]] = r
    modules = {}
    order = []
    for f in rows_src:
        name = module_name(f)
        order.append(name)
        if name in done and done[name].get("source_sha256") == sha(f) and done[name].get("exit") == "0":
            modules[name] = done[name]
            continue
        if a.limit and len([m for m in modules.values() if m.get("exit") == "0"]) >= a.limit:
            continue
        print("compiling", name, flush=True)
        row = compile_one(f, a.build_dir, a.setup_template, LEAN)
        modules[name] = row
        a.receipt.write_text(json.dumps(
            {"scope": "per-seed cluster-budget module kernel compiles (scalar check only; no ball accepted)",
             "setup_template": str(a.setup_template),
             "modules": [modules[n] for n in order if n in modules]}, indent=1) + "\n")
        print(" ", "exit", row["exit"], "wall", row["wall_s"], "s", flush=True)
    ok = sum(1 for m in modules.values() if m.get("exit") == "0")
    total = len(order)
    print(f"done: {ok}/{total} modules exit 0")


if __name__ == "__main__":
    main()
