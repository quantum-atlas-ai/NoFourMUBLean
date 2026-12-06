import json, re, subprocess
from pathlib import Path
ROOT = Path("/home/agony/projects/qatlas-lean-lib-dev/NoFourMUBLean")
INPUT = ROOT/"pursuits/mub6/formalization/seed1-physical-20261205/sc175-pure-edge-arithmetic/KernelAtlas/Seed1Check/PhysicalPairs/Input.lean"
TB = ROOT/".replay/flexgate-development-20261205/seed1-threshold-rows/KernelAtlas/Seed1Check/PhysicalPairs"
ROW = ROOT/".replay/flexgate-development-20261205/seed1-threshold-next264/KernelAtlas/Seed1Check/PhysicalPairs/Rows/Row264.lean"
OUT = ROOT/".replay/exp-tree-wrap"
LEAN = "/home/agony/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
HEADER = """import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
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

theorem thresholdPairTree_eq (i j : Nat) (o u : Nat → Nat) (hi : i < 783) (hj : j < 783) :
    thresholdPair i o u j = thresholdPairTree i o u j := by
  have hA := labTree_eq ⟨i, hi⟩
  have hB := labTree_eq ⟨j, hj⟩
  simp only [thresholdPair, thresholdPairTree, hA, hB]

theorem allNat_congr {n : Nat} {f g : Nat → Bool} (h : ∀ k < n, f k = g k) :
    allNat n f = allNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n && allNat n f) = (g n && allNat n g)
    rw [h n (by omega), ih (fun k hk => h k (by omega))]

theorem segment_congr {f g : Nat → Bool} (start count : Nat)
    (h : ∀ k, k < count → f (start+k) = g (start+k)) :
    segment f start count ↔ segment g start count := by
  unfold segment
  constructor
  · intro hf
    exact Eq.trans (allNat_congr (fun k hk => (h k hk).symm)) hf
  · intro hg
    exact Eq.trans (allNat_congr h) hg

theorem threshold_segment_tree (i : Nat) (o u : Nat → Nat) (lo count : Nat)
    (hi : i<783) (hbound : i+lo+count≤783)
    (h : segment (fun k => thresholdPairTree i o u (i+k)) lo count) :
    segment (fun k => checkPair i o u (i+k)) lo count := by
  apply threshold_segment i o u lo count hi hbound
  exact (segment_congr lo count (fun k hk =>
    (thresholdPairTree_eq i (i+(lo+k)) o u hi (by omega)).symm)).mp h

"""
def parse():
    b = INPUT.read_text().split("def labs2 : List Lab := [",1)[1].split("\n]",1)[0]
    return [e.strip() for e in re.findall(r"⟨([^⟩]+)⟩", b)]
def tree(es, lo, hi):
    if hi-lo==1: return f"⟨{es[lo]}⟩"
    m=(lo+hi)//2
    return f"(if j < {m} then {tree(es,lo,m)} else {tree(es,m,hi)})"
es = parse(); assert len(es)==783
tree_def = ("def labTree (j : Nat) : Lab :=\n  if j < 783 then "+tree(es,0,len(es))+" else labD\n"
            "deriving instance DecidableEq for Lab\n\n"
            "theorem labTree_eq : ∀ j : Fin 783, labTree j.val = labs2.getD j.val labD := by\n  decide +kernel\n\n")
src = ROW.read_text()
ohint = re.search(r"private def oHint.*", src).group(0).replace("private def","def")
uhint = re.search(r"private def uHint.*", src).group(0).replace("private def","def")
hints = ohint+"\n"+uhint+"\n"
passes = ("theorem pass000 :\n    segment (fun k => checkPair 264 oHint uHint (264+k)) 0 16 := by\n"
          "  exact threshold_segment_tree 264 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)\n\n"
          "theorem pass512 :\n    segment (fun k => checkPair 264 oHint uHint (264+k)) 512 7 := by\n"
          "  exact threshold_segment_tree 264 oHint uHint 512 7 (by decide) (by decide) (by decide +kernel)\n")
work = OUT/"TreeWrap"; work.mkdir(parents=True, exist_ok=True)
(work/"TreeWrap.lean").write_text(HEADER+tree_def+PAIR_TREE+hints+passes+FOOT)
base = json.load(open(TB/"ThresholdBridge.setup.json"))
base["importArts"]["KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge"]=[[str(TB/"ThresholdBridge.olean")]]
base["name"]="TreeWrap"
json.dump(base, open(work/"TreeWrap.setup.json","w"))
cmd=["/usr/bin/time","-f","wall=%e peak_KiB=%M exit=%x",LEAN,"-j1","-M6144","--setup",str(work/"TreeWrap.setup.json"),
     "--profile","-o",str(work/"TreeWrap.olean"),str(work/"TreeWrap.lean")]
p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
(work/"profile.log").write_text(p.stdout)
tcs=[(float(m.group(1)) if m.group(2)=="s" else float(m.group(1))/1000) for m in re.finditer(r"^type checking took ([0-9.]+)(ms|s)$",p.stdout,re.M)]
tac=[m.group(0) for m in re.finditer(r"^tactic execution of \S+ took [0-9.]+(ms|s)$",p.stdout,re.M)]
w=re.search(r"wall=([0-9.]+) peak_KiB=([0-9]+) exit=([0-9]+)",p.stdout)
errs=[l for l in p.stdout.splitlines() if "error" in l.lower()][:4]
print(f"TreeWrap: tc={tcs} tac={tac} wall={w.group(1) if w else '?'} exit={w.group(3) if w else '?'} errs={len(errs)}", flush=True)
for e in errs: print("   ", e[:200], flush=True)
