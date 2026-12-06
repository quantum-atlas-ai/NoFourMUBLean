import json, re, subprocess
from pathlib import Path
ROOT = Path("/home/agony/projects/qatlas-lean-lib-dev/NoFourMUBLean")
TB = ROOT/".replay/flexgate-development-20261205/seed1-threshold-rows/KernelAtlas/Seed1Check/PhysicalPairs"
OUT = ROOT/".replay/exp-lookup-cost"
LEAN = "/home/agony/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
HEADER = """import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.Seed1Check.PhysicalColor (orth cross)
open NoFourMUBs.KernelAtlas.Seed1Check.CachedLabels (cache)
open NoFourMUBs.KernelAtlas.Seed1Check.DirectThreshold (cuts valid_for)

"""
FOOT = "\nend NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs\n"
CASES = {
 "M10_rowB": "theorem t : ∀ k : Fin 519, (labs2.getD (264+k.val) labD).sn < 2^64 := by decide +kernel",
 "M11_rowA": "theorem t : ∀ k : Fin 519, (labs2.getD 264 labD).sn < 2^64 := by decide +kernel",
 "M12_rowOrth": "theorem t : ∀ k : Fin 519, orth (264+k.val) < 2^783 := by decide +kernel",
 "M13_rowCross": "theorem t : ∀ k : Fin 519, cross (264+k.val) < 2^783 := by decide +kernel",
}
base = json.load(open(TB/"ThresholdBridge.setup.json"))
base["importArts"]["KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge"] = [[str(TB/"ThresholdBridge.olean")]]
for name, body in CASES.items():
    work = OUT/name; work.mkdir(parents=True, exist_ok=True)
    (work/f"{name}.lean").write_text(HEADER+body+FOOT)
    s = dict(base); s["name"] = name
    json.dump(s, open(work/f"{name}.setup.json","w"))
    cmd = ["/usr/bin/time","-f","wall=%e peak_KiB=%M exit=%x",LEAN,"-j1","-M6144",
           "--setup",str(work/f"{name}.setup.json"),"--profile","-o",str(work/f"{name}.olean"),str(work/f"{name}.lean")]
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (work/"profile.log").write_text(p.stdout)
    tc = [m.group(1)+m.group(2) for m in re.finditer(r"^type checking took ([0-9.]+)(ms|s)$", p.stdout, re.M)]
    cum = re.search(r"^\ttype checking ([0-9.]+)(ms|s)$", p.stdout, re.M)
    wall = re.search(r"wall=([0-9.]+) peak_KiB=([0-9]+) exit=([0-9]+)", p.stdout)
    print(f"{name}: decl_tc={tc} cum_tc={cum.group(1)+cum.group(2) if cum else '?'} "
          f"wall={wall.group(1) if wall else '?'} exit={wall.group(3) if wall else '?'}", flush=True)
