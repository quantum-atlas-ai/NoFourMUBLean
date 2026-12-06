import json, re, subprocess
from pathlib import Path
ROOT = Path("/home/agony/projects/qatlas-lean-lib-dev/NoFourMUBLean")
INPUT = ROOT/"pursuits/mub6/formalization/seed1-physical-20261205/sc175-pure-edge-arithmetic/KernelAtlas/Seed1Check/PhysicalPairs/Input.lean"
TB = ROOT/".replay/flexgate-development-20261205/seed1-threshold-rows/KernelAtlas/Seed1Check/PhysicalPairs"
ROW = ROOT/".replay/flexgate-development-20261205/seed1-threshold-next264/KernelAtlas/Seed1Check/PhysicalPairs/Rows/Row264.lean"
OUT = ROOT/".replay/exp-tree-row2"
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
def parse():
    b = INPUT.read_text().split("def labs2 : List Lab := [",1)[1].split("\n]",1)[0]
    return [e.strip() for e in re.findall(r"⟨([^⟩]+)⟩", b)]
def tree(es, lo, hi):
    if hi-lo==1: return f"⟨{es[lo]}⟩"
    m=(lo+hi)//2
    return f"(if j < {m} then {tree(es,lo,m)} else {tree(es,m,hi)})"
es = parse(); assert len(es)==783
tree_def = "def labTree (j : Nat) : Lab :=\n  if j < 783 then "+tree(es,0,len(es))+" else labD\n\n"
src = ROW.read_text()
ohint = re.search(r"private def oHint.*", src).group(0).replace("private def","def")
uhint = re.search(r"private def uHint.*", src).group(0).replace("private def","def")
hints = ohint+"\n"+uhint+"\n"
segs = [(int(a),int(b)) for a,b in re.findall(r"checkPair 264 oHint uHint \(264\+k\)\) (\d+) (\d+)", src)]
def passes(fn):
    return "".join(f"theorem pass{a:03d} :\n    segment (fun k => {fn} 264 oHint uHint (264+k)) {a} {n} := by\n  decide +kernel\n\n" for a,n in segs)
cases = {
 "ListRow264": hints + passes("thresholdPair"),
 "TreeRow264": tree_def + PAIR_TREE + hints + passes("thresholdPairTree"),
}
OUT.mkdir(parents=True, exist_ok=True)
base = json.load(open(TB/"ThresholdBridge.setup.json"))
base["importArts"]["KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge"]=[[str(TB/"ThresholdBridge.olean")]]
for name, body in cases.items():
    work = OUT/name; work.mkdir(parents=True, exist_ok=True)
    (work/f"{name}.lean").write_text(HEADER+body+FOOT)
    s=dict(base); s["name"]=name
    json.dump(s, open(work/f"{name}.setup.json","w"))
    cmd=["/usr/bin/time","-f","wall=%e peak_KiB=%M exit=%x",LEAN,"-j1","-M6144","--setup",str(work/f"{name}.setup.json"),
         "--profile","-o",str(work/f"{name}.olean"),str(work/f"{name}.lean")]
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (work/"profile.log").write_text(p.stdout)
    tcs=[(float(m.group(1)) if m.group(2)=="s" else float(m.group(1))/1000) for m in re.finditer(r"^type checking took ([0-9.]+)(ms|s)$",p.stdout,re.M)]
    w=re.search(r"wall=([0-9.]+) peak_KiB=([0-9]+) exit=([0-9]+)",p.stdout)
    errs=[l for l in p.stdout.splitlines() if "error" in l.lower()][:3]
    print(f"{name}: segs={len(segs)} tc_lines={len(tcs)} sum={sum(tcs):.1f}s max={max(tcs) if tcs else 0:.2f}s "
          f"wall={w.group(1) if w else '?'} exit={w.group(3) if w else '?'} errs={len(errs)}", flush=True)
    for e in errs: print("   ", e[:180], flush=True)
