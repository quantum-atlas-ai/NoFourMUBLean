"""Isolate the per-pair cost components of a Stage C threshold row.

Each measurement lives in its own module so that the single
`type checking took` line from --profile is unambiguous. The row-constant
lookups (A, a, orth i, cross i) and the varying ones (B, b, orth j,
cross j) are measured separately, plus one full `thresholdPair` evaluation
with the real Row264 hints.
"""
import json
import re
import subprocess
from pathlib import Path

ROOT = Path("/home/agony/projects/qatlas-lean-lib-dev/NoFourMUBLean")
TB = ROOT / ".replay/flexgate-development-20261205/seed1-threshold-rows/KernelAtlas/Seed1Check/PhysicalPairs"
ROW = ROOT / ".replay/flexgate-development-20261205/seed1-threshold-next264/KernelAtlas/Seed1Check/PhysicalPairs/Rows/Row264.lean"
OUT = ROOT / ".replay/exp-lookup-cost"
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

row_src = ROW.read_text()
ohint = re.search(r"private def oHint.*", row_src).group(0).replace("private def", "def")
uhint = re.search(r"private def uHint.*", row_src).group(0).replace("private def", "def")

CASES = {
    "M1_labs264": "theorem t : (labs2.getD 264 labD).sn < 2^64 := by decide +kernel",
    "M2_labs700": "theorem t : (labs2.getD 700 labD).sn < 2^64 := by decide +kernel",
    "M3_labsAll": "theorem t : ∀ j : Fin 783, (labs2.getD j.val labD).sn < 2^64 := by decide +kernel",
    "M4_orthAll": "theorem t : ∀ j : Fin 783, orth j.val < 2^783 := by decide +kernel",
    "M5_crossAll": "theorem t : ∀ j : Fin 783, cross j.val < 2^783 := by decide +kernel",
    "M6_cutsAll": "theorem t : ∀ j : Fin 1566, cuts j.val < 2^256 := by decide +kernel",
    "M7_pair700": ohint + "\n" + uhint + "\ntheorem t : thresholdPair 264 oHint uHint 700 = true := by decide +kernel",
    "M8_pair264": ohint + "\n" + uhint + "\ntheorem t : thresholdPair 264 oHint uHint 264 = true := by decide +kernel",
    "M9_seg16": ohint + "\n" + uhint + "\ntheorem t : segment (fun k => thresholdPair 264 oHint uHint (264+k)) 0 16 = true := by decide +kernel",
}


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    base = json.load(open(TB / "ThresholdBridge.setup.json"))
    base["importArts"]["KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge"] = [
        [str(TB / "ThresholdBridge.olean")]]
    for name, body in CASES.items():
        work = OUT / name
        work.mkdir(parents=True, exist_ok=True)
        (work / f"{name}.lean").write_text(HEADER + body + FOOT)
        setup = dict(base)
        setup["name"] = name
        json.dump(setup, open(work / f"{name}.setup.json", "w"))
        cmd = ["/usr/bin/time", "-f", "wall=%e peak_KiB=%M exit=%x", LEAN, "-j1", "-M6144",
               "--setup", str(work / f"{name}.setup.json"), "--profile",
               "-o", str(work / f"{name}.olean"), str(work / f"{name}.lean")]
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        text = proc.stdout
        (work / "profile.log").write_text(text)
        tc = [m.group(1) + m.group(2) for m in re.finditer(r"^type checking took ([0-9.]+)(ms|s)$", text, re.M)]
        imp = re.search(r"^import took ([0-9.]+)(ms|s)$", text, re.M)
        wall = re.search(r"wall=([0-9.]+) peak_KiB=([0-9]+) exit=([0-9]+)", text)
        err = [l for l in text.splitlines() if "error" in l.lower()][:3]
        print(f"{name}: tc={tc} import={imp.group(1)+imp.group(2) if imp else '?'} "
              f"wall={wall.group(1) if wall else '?'} exit={wall.group(3) if wall else '?'} "
              f"errors={len(err)}", flush=True)
        for e in err:
            print("   ", e[:160], flush=True)


if __name__ == "__main__":
    main()
