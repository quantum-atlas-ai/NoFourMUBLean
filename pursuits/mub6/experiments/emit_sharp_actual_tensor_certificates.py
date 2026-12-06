"""Emit independent integer reference and cross-product norm certificates.

Actual physical interval-entry obligations are explicitly separate.  Each
rounded matrix is the same checked Gram numerator and original flattened order.
"""
import argparse
import gzip
import hashlib
import json
import re
from fractions import Fraction as F
from pathlib import Path

from check_sharp_normal_tensors import interval

Q=2**50
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rat(x):
    x=F(x);return f"({x.numerator}/{x.denominator}:ℚ)"
def lean_lists(rows):
    return "!["+ ",\n  ".join("["+",".join(map(str,r))+"]"for r in rows)+"]"
def lean_vec(xs):return "!["+ ",".join(map(str,xs))+"]"
def nums(source,key,n,m):
    s=source.read_text().split("def "+key)[1].split(":=")[1].split("def ")[0]
    a=list(map(int,re.findall(r"-?\d+",s)))
    assert len(a)==n*m,(key,len(a),n*m)
    return [a[i*m:(i+1)*m]for i in range(n)]
def mid(a):
    lo,hi=interval(a);return (lo+hi)/2

HEAD="""import MUB6Joint.SharpRawRounded
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open SharpRawTensor.Rounded NormalGram.Seed0
"""
NS="MUB6Joint.Seed3SharpActual"
MOD="MUB6Joint.Seed3SharpActual"
AUDIT="""run_cmd do
  for ax in ← Lean.collectAxioms ``%s do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
"""

def emit(packet,plan,gram,out):
    p=json.loads(gzip.decompress(packet.read_bytes()));a=json.loads(gzip.decompress(plan.read_bytes()))
    assert a["packet_sha256"]==sha(packet)
    out.mkdir(parents=True,exist_ok=True)
    registry={}
    def put(stem,module,src,deps):
        path=out/(stem+".lean");path.write_text(src)
        registry[stem]={"module":module,"source_sha256":sha(path),"deps":deps}
    w=[[round(mid(v)*Q)for v in row]for row in p["source_matrices"]["W"]]
    h=HEAD.replace("import Lean.Util", "import MUB6Joint.Seed3FineJacobian\nimport MUB6Joint.Seed3FineLeft\nimport Lean.Util")
    h+=f'namespace {NS}\n'
    h+='open ExactCenterGram.Seed3.Fine (wNum W0 wRef)\n'
    h+='def wRows : Fin 21→List ℤ := '+lean_lists(w)+'\n'
    h+='''theorem w_lengths : ∀ i, (wRows i).length=30 := by decide +kernel
theorem w_entry : ∀ i j, (wRows i).getD j.val 0 = wNum i j := by
  intro i
  fin_cases i <;> decide +kernel
theorem w_binding : W0 = RoundedCrossProduct.realMatrix (k:=30) wRows scale := by
  ext i j
  simp only [W0,NormalGram.lift,Matrix.map_apply,Rat.coe_castHom,wRef,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_pow,Rat.cast_ofNat,RoundedCrossProduct.realMatrix,w_entry,scale,Int.cast_pow,Int.cast_ofNat]
'''
    h+=AUDIT%'w_binding'+f'end {NS}\n'
    put("WRows",MOD+".WRows",h,[])
    for key,q in a["matrices"].items():
        kind=key.upper();ns=f'{NS}.{kind}';module=f'{MOD}.{kind}';n=q["width"]
        raw=q["raw_num"];err=q["raw_error_num"]
        rawCols=list(map(list,zip(*raw)));errCols=list(map(list,zip(*err)))
        cdata=(gram/(kind+".lean")).read_text().split("def numeratorRows")[1].split(":=")[1].split("def factorRows")[0]
        vals=[int(x)for x in re.findall(r"-?\d+",cdata)]
        assert len(vals)==21*n
        C=[vals[i*n:(i+1)*n]for i in range(21)]
        masses=[sum((sum(x*y for x,y in zip(w[i],col))-2**60*C[i][j])**2 for j,col in enumerate(rawCols))
                for i in range(21)]
        assert F(sum(masses),Q**4)==F(q["projection_error_sq"])
        data=HEAD.replace("import Lean.Util",f"import {MOD}.WRows\nimport MUB6Joint.Seed3SharpGram.{kind}\nimport Lean.Util")
        data+=f'namespace {ns}\nopen {NS} (wRows w_lengths w_binding)\n'
        data+=f"def rawCols : Fin {n}→List ℤ := "+lean_lists(rawCols)+'\n'
        data+=f"def errCols : Fin {n}→List ℤ := "+lean_lists(errCols)+'\n'
        data+=f"def rowMass : Fin 21→ℤ := "+lean_vec(masses)+'\n'
        data+=f"def rawError : ℚ := {rat(q['raw_error_bound'])}\ndef rawNorm : ℚ := {rat(q['raw_reference_norm'])}\ndef projError : ℚ := {rat(q['projection_error_bound'])}\n"
        data+=f"def targetNum : Matrix (Fin 21) (Fin {n}) ℤ := MUB6Joint.Seed3SharpGram.{kind}.cert.toCert.numerator\n"
        data+='''theorem lengths_raw : ∀ j, (rawCols j).length=30 := by decide +kernel
theorem lengths_err : ∀ j, (errCols j).length=30 := by decide +kernel
theorem raw_mass : massCheck rawCols rawNorm := by unfold massCheck; decide +kernel
theorem err_mass : massCheck errCols rawError := by unfold massCheck; decide +kernel
'''
        data+=f'end {ns}\n'
        put(kind+"Data",module+".Data",data,["WRows"])
        for k in range(7):
            stem=f'{kind}Projection{k:02}';mod=f'{module}.Projection{k:02}'
            code=HEAD.replace("import Lean.Util",f"import {module}.Data\nimport Lean.Util")
            code+=f'namespace {ns}\nopen {NS} (wRows)\n'
            for i in range(3*k,3*k+3):
                code+=f'''theorem projection_row{i:02} :
    (∑ j, (RoundedCrossProduct.errorEntry wRows rawCols (scaledC targetNum) scale {i} j)^2) = rowMass {i} := by decide +kernel
'''
            code+=f'end {ns}\n'
            put(stem,mod,code,[kind+"Data"])
        code=HEAD.replace("import Lean.Util",'\n'.join(f"import {module}.Projection{k:02}"for k in range(7))+"\nimport Lean.Util")
        code+=f'namespace {ns}\nopen {NS} (wRows w_lengths w_binding)\n'
        code+='''theorem projection_mass_binding (i : Fin 21) :
    (∑ j, (RoundedCrossProduct.errorEntry wRows rawCols (scaledC targetNum) scale i j)^2) = rowMass i := by
  fin_cases i
'''
        code+=''.join(f'  · exact projection_row{i:02}\n'for i in range(21))
        code+=f'''theorem projection_mass : projectionCheck wRows rawCols targetNum projError := by
  unfold projectionCheck
  simp_rw [projection_mass_binding]
  decide +kernel
theorem raw_ref_op : Op (real rawCols) (rawNorm:ℝ) :=
  reference_op rawCols lengths_raw rawNorm (by decide +kernel) raw_mass
theorem actual_proj_error : Op (ExactCenterGram.Seed3.Fine.W0*real rawCols -
    RoundedGramCertificate.realMatrix targetNum (2^40)) (projError:ℝ) := by
  rw [w_binding]
  exact projection_op wRows rawCols targetNum w_lengths lengths_raw projError (by decide +kernel) projection_mass
'''
        code+=AUDIT%'actual_proj_error'+f'end {ns}\n'
        put(kind+"Numeric",module+".Numeric",code,[f'{kind}Projection{k:02}'for k in range(7)])
    (out/"manifest.json").write_text(json.dumps({"scope":"exact numerical raw reference and projection error; true physical interval-entry conditions excluded",
        "source_packet_sha256":sha(packet),"plan_sha256":sha(plan),"modules":registry},indent=2)+"\n")
    print("emitted",len(registry),"numerical modules")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("packet",type=Path);p.add_argument("plan",type=Path);p.add_argument("gram",type=Path);p.add_argument("out",type=Path)
    a=p.parse_args();emit(a.packet,a.plan,a.gram,a.out)
