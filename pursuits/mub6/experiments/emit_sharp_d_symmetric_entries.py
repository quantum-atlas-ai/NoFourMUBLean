"""Reindex the original D physical checks via exact symmetry (no column deletion)."""
import argparse,gzip,hashlib,json,shutil
from pathlib import Path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def emit(plan,source,out):
    p=json.load(gzip.open(plan,'rt'))["matrices"]["d"]
    for name in ("raw_num","raw_error_num"):
     assert all(row[21*a+b]==row[21*b+a] for row in p[name] for a in range(21)for b in range(21))
    out.mkdir(parents=True,exist_ok=True)
    m=json.loads((source/"manifest.json").read_text())["modules"]
    shutil.copyfile(source/"DCheck.lean",out/"DCheck.lean")
    reg={ "DSymmetry":{"module":"MUB6Joint.DSymmetry","deps":[],"source_sha256":sha(out/"DSymmetry.lean")},
          "DCheck":m["DCheck"]}
    R="MUB6Joint.Seed3SharpActual.D.Physical"
    header=f"""import MUB6Joint.DSymmetry
import {R}.Check
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Matrix QatlibOpenQuestions.MUB6.SeedAtlas
open SharpRawTensor SharpRawTensor.Rounded
namespace {R}
open MUB6Joint.Seed3SharpActual.D (rawCols errCols)
"""
    text=header+"""
theorem raw_cols_symm : ∀ i j : Fin 21, rawCols (orderD (i,j))=rawCols (orderD (j,i)) := by decide +kernel
theorem err_cols_symm : ∀ i j : Fin 21, errCols (orderD (i,j))=errCols (orderD (j,i)) := by decide +kernel

theorem entry_symm (i : Fin 30) (a b : Fin 21) :
    entryCheck i (orderD (a,b)) ↔ entryCheck i (orderD (b,a)) := by
  unfold entryCheck
  rw [d_raw_box_symm,show rational rawCols i (orderD (a,b))=rational rawCols i (orderD (b,a)) by
      unfold rational num; rw [raw_cols_symm],
    show rational errCols i (orderD (a,b))=rational errCols i (orderD (b,a)) by
      unfold rational num; rw [err_cols_symm]]
run_cmd do
  for ax in ← Lean.collectAxioms ``entry_symm do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed3SharpActual.D.Physical
"""
    f=out/"DTransport.lean";f.write_text(text);reg["DTransport"]={"module":R+".Transport","deps":["DCheck","DSymmetry"],"source_sha256":sha(f)}
    for i in range(30):
        h=header.replace(f"import {R}.Check",f"import {R}.Transport")
        for a in range(21):
            h+=f"""theorem row{i:02}_upper{a:02} : ∀ k : Fin {21-a},
    entryCheck {i} (orderD ({a},⟨{a}+k.val,by omega⟩)) := by decide +kernel
"""
        h+=f"""theorem row{i:02}_upper (a b : Fin 21) (hab : a.val≤b.val) :
    entryCheck {i} (orderD (a,b)) := by
  fin_cases a
"""
        for a in range(21):
            h+=f"""  · change {a} ≤ b.val at hab
    change entryCheck {i} (orderD ({a},b))
    let k : Fin {21-a} := ⟨b.val-{a},by omega⟩
    have e : (⟨{a}+k.val,by omega⟩ : Fin 21)=b := by
      apply Fin.ext
      dsimp [k]
      omega
    simpa only [e] using row{i:02}_upper{a:02} k
"""
        h+=f"""theorem row{i:02} (j : Fin 441) : entryCheck {i} j := by
  let a := (orderD.symm j).1
  let b := (orderD.symm j).2
  have e : orderD (a,b)=j := orderD.apply_symm_apply j
  rw [←e]
  by_cases h : a.val≤b.val
  · exact row{i:02}_upper a b h
  · exact (entry_symm {i} a b).mpr (row{i:02}_upper b a (by omega))
end {R}
"""
        f=out/f"DEntry{i:02}.lean";f.write_text(h)
        reg[f"DEntry{i:02}"]={"module":R+f".Row{i:02}","deps":["DTransport"],"source_sha256":sha(f)}
    # retain original all-row consumer, separate from symmetric finite leaves
    shutil.copyfile(source/"DPhysical.lean",out/"DPhysical.lean");reg["DPhysical"]=m["DPhysical"]
    (out/"manifest.json").write_text(json.dumps({"scope":"same original D complete ordered entries through exact raw/box symmetry; no proof counted until kernel",
      "plan_sha256":sha(plan),"original_ordered_checks":30*441,"canonical_checks":30*231,
      "transported_checks":30*(441-231),"modules":reg},indent=2)+"\n")
    print("canonical 6930, transported 6300, all 13230 original checks")
if __name__=="__main__":
 p=argparse.ArgumentParser(description=__doc__)
 for k in ("plan","source","out"):p.add_argument(k,type=Path)
 a=p.parse_args();emit(a.plan,a.source,a.out)
