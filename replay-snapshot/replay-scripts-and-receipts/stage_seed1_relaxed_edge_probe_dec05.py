"""Run the original SC175 physical edge predicate on seed 1's published inputs."""
from pathlib import Path
import gzip
import json
import sys

from continue_proofs_dec03 import build,t

repo=t.parent/"mub6-fourier-sc175-20261204"
sys.path.insert(0,str(repo/"pursuits/mub6/experiments"))
from export_sc175_color_cover import lean_table
from export_sc175_pair_checks import search_tree

project=t/"sc175-factored-release"
prefix="KernelAtlas.Seed1Check.Relaxed"
ns="NoFourMUBs."+prefix
owner=project/"kernel_atlas/lean"/Path(prefix.replace(".","/"))
source=t/"seed1-from-original-source-stagec"
stream=t/"seed1-relaxed-physical-pairs"
graph=json.loads(gzip.decompress((t/"seed1-exact-relaxation-and-required-pairs.json.gz").read_bytes()))
row=json.loads((stream/"Row000.json").read_bytes())
assert not row["needs_another_witness"] and row["row"]==0

def emit(name,imports,body):
    header=f"""set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace {ns}
open NoFourMUBs.KernelAtlas

"""
    (owner/(name+".lean")).write_text("".join(f"import {x}\n" for x in imports)
                                       +"\n"+header+body+f"\nend {ns}\n")

owner.mkdir(parents=True,exist_ok=True)
data=(source/"numeric/Data.lean").read_text().split("def T1_0 :",1)[0]
cfg="def cfg :" + data.split("def cfg :",1)[1]
raw=(source/"tangent-96-bits/T2Data.lean").read_text().split("\nend ",1)[0]
tangent="def tcfg2 :" + raw.split("def tcfg2 :",1)[1]
raw=(source/"numeric/L2Data.lean").read_text().split("theorem labs2OK",1)[0]
labels="def labs2 : List Lab :=" + raw.split("def labs2 : List Lab :=",1)[1]
assert tangent.count("  g := 96")==1 and labels.count("⟨")==783
data=cfg+tangent+"\n"+labels+"\n"+lean_table("orth",list(map(lambda x:int(x,16),graph["orth"])))+lean_table(
    "cross",list(map(lambda x:int(x,16),graph["cross"])))
emit("Data",["KernelAtlas.X.SC175.UpperPairs.Decision"],data+"""
/-- Test both physical relations for the exact labelled pair at the given hint words. -/
def checkPair (i : Nat) (o u : Nat → Nat) (j : Nat) : Bool :=
  NoFourMUBs.KernelAtlas.X.SC175.UpperPairs.decision tab cfg pq t2cfg tq2 labs2 orth cross i j (o j) (u j)
""")

words = [{j:w for kind,j,w in row["witnesses"] if kind==k} for k in ("O","U")]
arith = "\n".join(f"def hint{k} (j : Nat) : Nat := {search_tree(sorted(d.items()))}" for k,d in zip(("O","U"),words,strict=True))
emit("Row000Hints",[prefix+".Data"],arith)

parts=[j for j in range(0,783,16)]
for j in parts:
    amount=min(783-j,16)
    emit(f"Row000Part{j:03}",[prefix+".Row000Hints", "Lean.Util.CollectAxioms"],f"""
/-- The original seed 1 physical pair tests for the first row in this index range. -/
theorem pass{j:03} :
    allNat {amount} (fun k => checkPair 0 hintO hintU ({j} + k)) = true := by decide +kernel

#print axioms pass{j:03}
run_cmd do
  for ax in ← Lean.collectAxioms ``pass{j:03} do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
""")

if __name__=="__main__":
    build("seed1-relaxed-pilot-exact-integer-pairs",project,[prefix+".Row000Part000"],4)
