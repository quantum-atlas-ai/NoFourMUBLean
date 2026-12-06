"""Emit original 16 output-readout groups and 112 exact rounded Gram modules.

Each numerical operator certificate has a separate source-binding obligation.
The scalar T0 check uses the original reproduced strict cap distance and
actual proposed input errors.  Actual target chart and original cap geometry,
per-output amplitude, products and root transfer remain proof obligations.
"""
import argparse,gzip,hashlib,json
from fractions import Fraction as F
from pathlib import Path
from emit_sharp_actual_tensor_certificates import lean_lists,lean_vec,rat
from plan_sharp_actual_tensor_bounds import frame_exact,Q,ceil_sqrt_rational

NS="MUB6Joint.Seed3Weighted"
HEAD="""import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRoundedGramList
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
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
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def vec_matrix(A):return lean_vec([lean_vec(r)for r in A])

def matrix_literal(name,rows,typ="ℤ"):
    return f'def {name} : Matrix (Fin {len(rows)}) (Fin {len(rows[0])}) {typ} := Matrix.of '+vec_matrix(rows)+'\n'

def emit(packet,frame,out):
    p=json.load(gzip.open(packet,'rt'));out.mkdir(parents=True,exist_ok=True);reg={}
    def put(stem,mod,text,deps):
        f=out/(stem+".lean");f.write_text(text);reg[stem]={"module":mod,"source_sha256":sha(f),"deps":deps}
    X=[[x[0]for x in row]for row in frame_exact(frame)]
    xd=36*288230376151711744
    xn=[[int(x*xd)for x in row]for row in X]
    assert all(F(xn[i][j],xd)==X[i][j] for i in range(36)for j in range(21))
    text=HEAD+f'namespace {NS}\n'+matrix_literal("xNum",xn)+f'def xDen : ℤ := {xd}\n'
    text+='def xRef : Matrix (Fin 36) (Fin 21) ℚ := fun i j => (xNum i j:ℚ)/(xDen:ℚ)\n'
    text+=f'end {NS}\n';put("Frame",NS+".Frame",text,[])
    for g in p["groups"]:
        gi=g["group"];prefix=f"G{gi:02}";ns=f"{NS}.{prefix}"
        source=HEAD.replace("import Lean.Util",f"import {NS}.Frame\nimport MUB6Joint.FineMatrixNorm\nimport Lean.Util")+f'namespace {ns}\n'
        source+=f'def originalGroup : ℕ := {gi}\ndef targetIndex : ℕ := {g["target"]}\n'
        source+=f'def rowPerm : Fin 3→Fin 6 := {lean_vec(g["rows"])}\ndef colPerm : Fin 3→Fin 6 := {lean_vec(g["cols"])}\n'
        source+=f'def winding : Fin 4→ℤ := {lean_vec(g["wind"])}\n'
        source+=f'def transposed : Bool := {"true" if g["operation"] in ("T","conjT") else "false"}\n'
        source+=f'def conjugated : Bool := {"true" if g["operation"] in ("conj","conjT") else "false"}\n'
        for name,key in (("m","target_frame"),("a","A"),("c","C")):
            cert=g[key];source+=matrix_literal(name+"Num",cert["numerator"])
            source+=f'def {name}Den : ℤ := {cert["denominator"]}\ndef {name}Ref : Matrix (Fin 4) (Fin {len(cert["numerator"][0])}) ℚ := fun i j=>({name}Num i j:ℚ)/({name}Den:ℚ)\n'
        source+=matrix_literal("corner",g["corner_readout"])
        source+=f'def cFrob : ℚ := {rat(g["C_frob"])}\ndef aFrob : ℚ := {rat(g["A_frob"])}\n'
        # Check multiplication on original row-major finite data and all original parameters.
        source+='''
theorem target_readout : ∀ i j, (mRef*aRef) i j=(corner i j:ℚ) := by
  intro i
  fin_cases i <;> decide +kernel
theorem normal_readout : ∀ i j, (aRef*MUB6Joint.Seed3Weighted.xRef) i j=cRef i j := by
  intro i
  fin_cases i <;> decide +kernel
theorem c_mass : (∑ i,∑ j,(cRef i j)^2)≤cFrob^2 := by decide +kernel
theorem a_mass : (∑ i,∑ j,(aRef i j)^2)≤aFrob^2 := by decide +kernel
'''
        source+=AUDIT%"``target_readout,``normal_readout,``c_mass,``a_mass"+f'end {ns}\n'
        put(prefix+"Readout",ns+".Readout",source,["Frame"])
        for key,cert in [("CW",g["CW"]),("AH2",g["AH2"])]+[(k.upper(),v)for k,v in g["tensors"].items()]:
            n=len(cert["rows"][0]);space=ns+"."+key
            s=HEAD+f'namespace {space}\n'
            s+=f'def cert : ListCertificate 4 {n} := ⟨{lean_lists(cert["rows"])},{lean_lists(cert["factor"])},{cert["denominator"]},{rat(cert["s"])},{rat(cert["c"])},{rat(cert["delta"])}⟩\n'
            s+=f'def error : ℚ := {rat(cert["error"])}\ndef total : ℚ := {rat(cert["bound"])}\n'
            s+='''theorem lengths : cert.rowLengths := by decide +kernel
theorem scalar : cert.toCert.scalarCheck := by decide +kernel
theorem entries : ∀ i j,cert.entryCheck i j := by decide +kernel
theorem rounded_bound : Op (realMatrix cert.toCert.numerator cert.toCert.denominator) (cert.c:ℝ) :=
  cert.toCert.operator_bound scalar (cert.checked lengths entries)
theorem budget : cert.c+error=total := by decide +kernel
'''
            s+=AUDIT%"``rounded_bound,``budget"+f'end {space}\n'
            put(prefix+key,space,s,[])
        # Scalar check over the exact computed output-specific estimates.
        keys=["CW","AH2","C","D","A2","T3","T4"]
        s=HEAD.replace("import Lean.Util","".join(f"import {ns}.{k}\n"for k in keys)+"import MUB6Joint.Seed3SharpPhysicalMonomial.Budget\nimport Lean.Util")+f'namespace {ns}\n'
        s+=f'def r : ℚ := {rat(p["r"])}\ndef tau : ℚ := {rat(p["tau"])}\n'
        for k in ("L3","L3a","L5","b0","k0","normal_second","T0"):s+=f'def {k} : ℚ := {rat(g[k])}\n'
        s+=f'def ampTable : Fin 90→ℚ := {lean_vec([rat(a)for a in g["amp"]])}\n'
        s+='''
open MUB6Joint.Seed3SharpPhysicalMonomial (velocityTable curvTable normalTable)
def speed (i : Fin 90) : ℚ := velocityTable i+r*curvTable i
theorem L3a_check : (∑ i, ampTable i*normalTable i*(speed i^3+3*curvTable i*speed i))=L3a := by decide +kernel
theorem L5_check : (∑ i, ampTable i*(speed i^5+10*curvTable i*speed i^3+15*curvTable i^2*speed i))=L5 := by decide +kernel
theorem L3_check : 24*CW.total^2≤L3^2 := by decide +kernel
theorem b0_check : T3.total*r^3/6+T4.total*r^4/24+L5*r^5/120=b0 := by decide +kernel
theorem k0_check : C.total*r+A2.total*r^2/2+L3a*r^3/6=k0 := by decide +kernel
theorem d_check : D.total+L3*(1000000001/1000000000)^2*
    ((1000000001/1000000000)*r+(348607/250000)*r^2/2)=normal_second := by decide +kernel
theorem T0_check : b0+k0*tau+normal_second*tau^2/2+
    L3*(1000000001/1000000000)^3*tau^3/6=T0 := by decide +kernel
'''
        for cap in g["caps"]:
            i=cap["cap"];sv=F(cap["s"]);sq=F(ceil_sqrt_rational(sv));rt=F(cap["target_r"]);delta=F(cap["delta2"])
            s+=f'''theorem cap{i:02}_margin : ({rat(sv)})≤({rat(sq)})^2 ∧
    0<({rat(rt)})*(1-({rat(sq)}))-AH2.total*({rat(delta)})/2-T0 := by decide +kernel
'''
        s+=AUDIT%"``L3a_check,``L5_check,``L3_check,``b0_check,``k0_check,``d_check,``T0_check"+f'end {ns}\n'
        put(prefix+"Budget",ns+".Budget",s,[prefix+k for k in keys])
    (out/"manifest.json").write_text(json.dumps({"scope":"exact group readout numerical source and rounded Gram candidates; physical source and cap chart consumers pending","packet_sha256":sha(packet),"frame_sha256":sha(frame),"groups":len(p["groups"]),"caps":p["cap_count"],"modules":reg},indent=2)+"\n")
    print("emitted",len(reg),"modules; groups",len(p["groups"]))
if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__);a.add_argument("packet",type=Path);a.add_argument("frame",type=Path);a.add_argument("out",type=Path)
    p=a.parse_args();emit(p.packet,p.frame,p.out)
