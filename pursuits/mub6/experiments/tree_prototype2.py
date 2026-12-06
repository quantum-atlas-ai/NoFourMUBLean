"""Clean re-run of the tree prototype: bridge cost plus segment comparisons.

Modules:
  TreeBridge     labTree + derived DecidableEq Lab + whole-range bridge
  TreeBridgeSn   the same bridge on the .sn projection only
  TreeSeg0       segment 0 (16 pairs, j = 264..279) through the tree
  TreeSeg512     segment 512 (7 pairs, j = 776..782) through the tree
  ListSeg0       segment 0 through the original list lookup (baseline)
  ListSeg512     segment 512 through the original list lookup (baseline)
"""
import json
import re
import subprocess
from pathlib import Path

ROOT = Path("/home/agony/projects/qatlas-lean-lib-dev/NoFourMUBLean")
INPUT = ROOT / ("pursuits/mub6/formalization/seed1-physical-20261205/"
                "sc175-pure-edge-arithmetic/KernelAtlas/Seed1Check/PhysicalPairs/Input.lean")
TB = ROOT / ".replay/flexgate-development-20261205/seed1-threshold-rows/KernelAtlas/Seed1Check/PhysicalPairs"
ROW = ROOT / ".replay/flexgate-development-20261205/seed1-threshold-next264/KernelAtlas/Seed1Check/PhysicalPairs/Rows/Row264.lean"
OUT = ROOT / ".replay/exp-tree-proto2"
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

PAIR_TREE = """def thresholdPairTree (i : Nat) (o u : Nat → Nat) (j : Nat) : Bool :=
  let A := labTree i
  let B := labTree j
  let a := CachedJoint.unpack (cache i)
  let b := CachedJoint.unpack (cache j)
  let cut := cuts (A.sn+B.sn)
  (((orth i).testBit j && (orth j).testBit i) || NoFourMUBs.KernelAtlas.DirectThreshold.fastO tab A B cut ||
      CachedJoint.jointOB tab cfg pq t2cfg tq2 A B a b (o j)) &&
  (((cross i).testBit j && (cross j).testBit i) || NoFourMUBs.KernelAtlas.DirectThreshold.fastU tab A B cut ||
      CachedJoint.jointUB tab cfg pq t2cfg tq2 A B a b (u j))

"""


def parse_entries():
    text = INPUT.read_text()
    block = text.split("def labs2 : List Lab := [", 1)[1].split("\n]", 1)[0]
    return [e.strip() for e in re.findall(r"⟨([^⟩]+)⟩", block)]


def tree(entries, lo, hi):
    if hi - lo == 1:
        return f"⟨{entries[lo]}⟩"
    mid = (lo + hi) // 2
    return f"(if j < {mid} then {tree(entries, lo, mid)} else {tree(entries, mid, hi)})"


def main():
    entries = parse_entries()
    assert len(entries) == 783, len(entries)
    tree_def = ("def labTree (j : Nat) : Lab :=\n  if j < 783 then "
                + tree(entries, 0, len(entries)) + " else labD\n")
    row_src = ROW.read_text()
    ohint = re.search(r"private def oHint.*", row_src).group(0).replace("private def", "def")
    uhint = re.search(r"private def uHint.*", row_src).group(0).replace("private def", "def")
    hints = ohint + "\n" + uhint + "\n"
    seg = lambda fn, a, n: (f"theorem t : segment (fun k => {fn} 264 oHint uHint (264+k)) {a} {n} = true := by\n"
                            f"  decide +kernel\n")
    cases = {
        "TreeBridge": tree_def + "deriving instance DecidableEq for Lab\n\n"
                     "theorem labTree_eq : ∀ j : Fin 783, labTree j.val = labs2.getD j.val labD := by\n  decide +kernel\n",
        "TreeBridgeSn": tree_def
                       + "theorem labTree_sn_eq : ∀ j : Fin 783, (labTree j.val).sn = (labs2.getD j.val labD).sn := by\n  decide +kernel\n",
        "TreeSeg0": tree_def + PAIR_TREE + hints + seg("thresholdPairTree", 0, 16),
        "TreeSeg512": tree_def + PAIR_TREE + hints + seg("thresholdPairTree", 512, 7),
        "ListSeg0": hints + seg("thresholdPair", 0, 16),
        "ListSeg512": hints + seg("thresholdPair", 512, 7),
    }
    OUT.mkdir(parents=True, exist_ok=True)
    base = json.load(open(TB / "ThresholdBridge.setup.json"))
    base["importArts"]["KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge"] = [
        [str(TB / "ThresholdBridge.olean")]]
    for name, bodytext in cases.items():
        work = OUT / name
        work.mkdir(parents=True, exist_ok=True)
        (work / f"{name}.lean").write_text(HEADER + bodytext + FOOT)
        s = dict(base)
        s["name"] = name
        json.dump(s, open(work / f"{name}.setup.json", "w"))
        cmd = ["/usr/bin/time", "-f", "wall=%e peak_KiB=%M exit=%x", LEAN, "-j1", "-M6144",
               "--setup", str(work / f"{name}.setup.json"), "--profile",
               "-o", str(work / f"{name}.olean"), str(work / f"{name}.lean")]
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (work / "profile.log").write_text(p.stdout)
        tcs = [m.group(1) + m.group(2) for m in
               re.finditer(r"^type checking took ([0-9.]+)(ms|s)$", p.stdout, re.M)]
        wall = re.search(r"wall=([0-9.]+) peak_KiB=([0-9]+) exit=([0-9]+)", p.stdout)
        errs = [l for l in p.stdout.splitlines() if "error" in l.lower()][:3]
        print(f"{name}: tc={tcs} wall={wall.group(1) if wall else '?'} "
              f"exit={wall.group(3) if wall else '?'} errs={len(errs)}", flush=True)
        for e in errs:
            print("   ", e[:170], flush=True)


if __name__ == "__main__":
    main()
