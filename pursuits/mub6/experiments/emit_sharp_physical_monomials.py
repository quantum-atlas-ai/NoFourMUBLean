"""Generate exact rounded curvature and true-box monomial candidate consumers.

The interval input and curvature-center equality are explicit checked
obligations. All 90 source indices survive. No claim of actual kernel success
is made by generation.
"""
import argparse
import hashlib
import json
from pathlib import Path
from emit_sharp_actual_tensor_certificates import rat, lean_lists, lean_vec

NS="MUB6Joint.Seed3SharpPhysicalMonomial"
HEAD="""import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRoundedGramList
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open RoundedGramCertificate NormalGram.Seed0
"""
AUDIT="""run_cmd do
  for n in [%s] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
"""

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def emit(preflight,out):
    data=json.loads(preflight.read_text())
    terms=data["terms"]
    assert [t["row"] for t in terms]==list(range(90))
    out.mkdir(parents=True,exist_ok=True)
    manifest={}
    def put(stem,mod,src,deps):
        p=out/(stem+".lean")
        p.write_text(src)
        manifest[stem]={"module":mod,"source_sha256":sha(p),"deps":deps}
    text=HEAD+f'namespace {NS}\n'
    for key in ("amp","velocity","curv","normal"):
        text+=f'def {key}Table : Fin 90 → ℚ := '+lean_vec([rat(t[key]) for t in terms])+'\n'
    text+=f'def radius : ℚ := {rat(data["ra"])}\n'
    text+='''def speed (n : Fin 90) : ℚ := velocityTable n+radius*curvTable n
def third (n : Fin 90) : ℚ := ampTable n*normalTable n*(speed n^3+3*curvTable n*speed n)
def fifth (n : Fin 90) : ℚ := ampTable n*(speed n^5+10*curvTable n*speed n^3+15*curvTable n^2*speed n)
theorem third_budget : (∑ n, third n)≤(1179/25:ℚ) := by decide +kernel
theorem fifth_budget : (∑ n, fifth n)≤(53809/500:ℚ) := by decide +kernel
'''
    text+=AUDIT%"``third_budget,``fifth_budget"+f'end {NS}\n'
    put("Budget",NS+".Budget",text,[])
    text=HEAD+f'import {NS}.Budget\n' # all imports must precede set_option
    text=HEAD.replace("import Lean.Util",f"import {NS}.Budget\nimport Lean.Util")+f'namespace {NS}\n'
    cert=[]
    for t in terms:
        c=t["curvature_certificate"];i=t["row"]
        assert c["denominator"]==2**50
        name=f'cert{i:02}'
        text+=f'def {name} : ListCertificate 4 4 := ⟨{lean_lists(c["numerator"])},{lean_lists(c["factor"])},2^50,{rat(c["s"])},{rat(c["c"])},{rat(c["delta"])}⟩\n'
        cert.append(name)
    text+='def cert : Fin 90 → ListCertificate 4 4 := '+lean_vec(cert)+'\n'
    text+=f'end {NS}\n'
    put("CurvatureData",NS+".CurvatureData",text,["Budget"])
    for g in range(15):
        stem=f"Numeric{g:02}"
        head=HEAD.replace("import Lean.Util",f"import {NS}.CurvatureData\nimport Lean.Util")+f"namespace {NS}\n"
        head+=f'''
theorem rounded_checks{g:02} : ∀ k : Fin 6,
    (cert ⟨{6*g}+k.val,by omega⟩).rowLengths ∧
    (cert ⟨{6*g}+k.val,by omega⟩).toCert.scalarCheck ∧
    (∀ i j,(cert ⟨{6*g}+k.val,by omega⟩).entryCheck i j) ∧
    (cert ⟨{6*g}+k.val,by omega⟩).c+8/2^32=curvTable ⟨{6*g}+k.val,by omega⟩ := by decide +kernel
'''
        head+=f'end {NS}\n'
        put(stem,NS+f".{stem}",head,["CurvatureData"])
    def aggregate(name,thm,statement,checkstem):
        text=f'theorem {name} (n : Fin 90) : {statement} := by\n'
        for g in range(15):
            lo=6*g;hi=lo+6
            if g<14:
                text+=f"  by_cases h{g} : n.val<{hi}\n  · "
                ind="    "
            else:
                text+="  ";ind="  "
            text+=f"let k : Fin 6 := ⟨n.val-{lo},by omega⟩\n"
            text+=f"{ind}have e : (⟨{lo}+k.val,by omega⟩ : Fin 90)=n := by\n{ind}  apply Fin.ext\n{ind}  dsimp [k]\n{ind}  omega\n"
            text+=f"{ind}simpa only [e] using {thm}{g:02} k\n"
        return text
    imports="".join(f"import {NS}.Numeric{g:02}\n" for g in range(15))
    text=HEAD.replace("import Lean.Util",imports+"import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation\nimport Lean.Util")+f"namespace {NS}\n"
    rounded_statement="(cert n).rowLengths ∧ (cert n).toCert.scalarCheck ∧ (∀ i j,(cert n).entryCheck i j) ∧ (cert n).c+8/2^32=curvTable n"
    text+=aggregate("rounded_checks","rounded_checks",rounded_statement,"Numeric")
    text+='''
theorem midpoint_op (n : Fin 90) : Op
    (realMatrix (cert n).toCert.numerator (cert n).toCert.denominator) ((cert n).c:ℝ) := by
  intro x
  have t := rounded_checks n
  exact (cert n).toCert.operator_bound t.2.1 ((cert n).checked t.1 t.2.2.1) x
'''
    text+=AUDIT%"``midpoint_op"+f"end {NS}\n"
    put("CurvatureNumeric",NS+".CurvatureNumeric",text,[f"Numeric{g:02}" for g in range(15)])
    # The actual physical source import is intentionally absent from all the
    # preceding numeric leaves, so those leaves can run while H2 is pending.
    chk=HEAD.replace("import Lean.Util",f"import MUB6Joint.PhysicalMonomialInputs\nimport {NS}.CurvatureNumeric\nimport Lean.Util")
    chk+=f"open SharpMonomialBoxes SharpMonomialBoxes.Seed3\nnamespace {NS}\n"
    chk+='''
def physicalCheck (n : Fin 90) : Prop :=
  ampCheck (ampBox n) (ampTable n) ∧
  0≤velocityTable n ∧ vecMass (velocityBox n)≤(velocityTable n)^2 ∧
  0≤normalTable n ∧ vecMass (normalBox n)≤(normalTable n)^2 ∧
  (∀ i j : Fin 4, (curvatureBox n i j).m=
    ((cert n).toCert.numerator i j:ℚ)/((cert n).toCert.denominator:ℚ)) ∧
  (∀ i j : Fin 4, (curvatureBox n i j).r≤2/2^32)
instance (n : Fin 90) : Decidable (physicalCheck n) := by unfold physicalCheck; infer_instance
'''
    chk+=f"end {NS}\n"
    put("PhysicalCheck",NS+".PhysicalCheck",chk,["CurvatureNumeric"])
    for g in range(15):
        code=HEAD.replace("import Lean.Util",f"import {NS}.PhysicalCheck\nimport Lean.Util")+f"namespace {NS}\n"
        code+=f'''theorem physical_checks{g:02} : ∀ k : Fin 6,
    physicalCheck ⟨{6*g}+k.val,by omega⟩ := by decide +kernel
end {NS}
'''
        put(f"Physical{g:02}",NS+f".Physical{g:02}",code,["PhysicalCheck"])
    imports="".join(f"import {NS}.Physical{g:02}\n" for g in range(15))
    text=HEAD.replace("import Lean.Util",imports+"import Lean.Util")
    text+=f"""open Metric SharpMonomialBoxes SharpMonomialBoxes.Seed3
namespace {NS}
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0003
"""
    text+=aggregate("physical_checks","physical_checks","physicalCheck n","Physical")
    text+='''
theorem physical_bounds (h v : Space)
    (hh : h∈closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v∈closedBall (rationalPoint verticalCenter) vertical.ε)
    (n : Fin 90) :
    Op (ampTrue h v n) (ampTable n:ℝ) ∧
    length (velocityTrue h v n)≤(velocityTable n:ℝ) ∧
    length (normalTrue h v n)≤(normalTable n:ℝ) ∧
    Op (curvatureTrue h v n) (curvTable n:ℝ) := by
  obtain ⟨a,v0,vel,n0,norm,eq,rad⟩ := physical_checks n
  refine ⟨amp_op _ _ (amp_mem h v hh hv n) _ a,
    vec_length_le _ _ (velocity_mem h v hh hv n) _ v0 vel,
    vec_length_le _ _ (normal_mem h v hh hv n) _ n0 norm,?_⟩
  have mid : (fun i j=>((curvatureBox n i j).m:ℝ)) =
      realMatrix (cert n).toCert.numerator (cert n).toCert.denominator := by
    ext i j
    have t := congrArg (fun q : ℚ=> (q:ℝ)) (eq i j)
    simpa only [realMatrix,Rat.cast_div,Rat.cast_intCast] using t
  have ref : Op (fun i j=>((curvatureBox n i j).m:ℝ)) ((cert n).c:ℝ) := by
    rw [mid]
    exact midpoint_op n
  have t := curvature_op (fun i j=>curvatureBox n i j) _ (curvature_mem h v hh hv n)
    ((2:ℝ)/2^32) ((cert n).c:ℝ) (by norm_num)
    (fun i j=>by
      have h := (Rat.cast_le (K:=ℝ)).mpr (rad i j)
      simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using h) ref
  have cost : ((cert n).c:ℝ)+4*(2/2^32)=(curvTable n:ℝ) := by
    have h := congrArg (fun q : ℚ=>(q:ℝ)) (rounded_checks n).2.2.2
    push_cast at h
    linarith only [h]
  rw [cost] at t
  exact t
'''
    text+=AUDIT%"``physical_bounds"+f"end {NS}\n"
    put("Final",NS,text,[f"Physical{g:02}" for g in range(15)])
    (out/"manifest.json").write_text(json.dumps({"scope":"physical monomial candidate source; numerical and actual physical verification separate",
      "source_preflight_sha256":sha(preflight),"row_count":90,"modules":manifest},indent=2)+"\n")
    print("emitted",len(manifest),"modules")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("preflight",type=Path);p.add_argument("out",type=Path)
    a=p.parse_args()
    emit(a.preflight,a.out)
