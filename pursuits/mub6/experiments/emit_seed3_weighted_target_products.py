"""Exact cross-product error candidates for the 16 original weighted readouts.

Bind every rounded reference column to its already verified numerical source.
Then certify C*P and A*H2 rounding via exact integer dot products, keeping
the actual physical approximation error a separate operator transport.
"""
import argparse,gzip,hashlib,json,re
from pathlib import Path
from fractions import Fraction as F
from emit_sharp_actual_tensor_certificates import lean_lists,rat
from plan_sharp_actual_tensor_bounds import mid,Q,ERR_W,ERR_H2
NS="MUB6Joint.Seed3Weighted"
HEAD="""import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRoundedCrossProduct
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open NormalGram.Seed0
"""
AUDIT="""run_cmd do
  for n in [%s] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
"""
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.load(gzip.open(p,"rt"))
def emit(target_plan,raw_plan,packet,gram,numeric,out):
    t=read(target_plan);r=read(raw_plan);p=read(packet)["source_matrices"]
    out.mkdir(parents=True,exist_ok=True);reg={}
    def put(stem,mod,code,deps):
        f=out/(stem+".lean");f.write_text(code)
        reg[stem]={"module":mod,"source_sha256":sha(f),"deps":deps}
    reference={}
    for key,q in r["matrices"].items():
        text=(gram/(key.upper()+".lean")).read_text().split("def numeratorRows")[1].split(":=")[1].split("def factorRows")[0]
        a=list(map(int,re.findall(r"-?\d+",text)));n=q["width"];assert len(a)==21*n
        reference[key.upper()]=[[2**10*x for x in a[i*n:(i+1)*n]]for i in range(21)]
    reference["CW"]=[[round(mid(x)*Q)for x in row]for row in p["W"]]
    reference["AH2"]=[[round(mid(x)*Q)for x in row]for row in p["H2"]]
    for key,mat in reference.items():
        n=len(mat[0]);k=len(mat);cols=list(map(list,zip(*mat)))
        mod=f"{NS}.Reference.{key}"
        if key=="CW":
            imports="import MUB6Joint.Seed3FineLeft\n"
            op="open ExactCenterGram.Seed3.Fine (wNum W0 wRef)\n"
            numerator="wNum i j"
            source="W0"
            proof='''  ext i j
  simp only [RoundedCrossProduct.realMatrix,Matrix.transpose_apply,entry_binding,W0,NormalGram.lift,Matrix.map_apply,
    Rat.coe_castHom,wRef,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,Int.cast_pow,Int.cast_ofNat]
'''
        elif key=="AH2":
            imports="import MUB6Joint.SourceNormBinding\n"
            op="open FirstHessian.Seed3.Fine (h2Num H20 h2Ref)\nopen SharpSourceNorm (cellOrder)\n"
            numerator="h2Num (cellOrder.symm i).1 (cellOrder.symm i).2 j"
            source="(fun i j=>H20 (cellOrder.symm i) j)"
            proof='''  ext i j
  simp only [RoundedCrossProduct.realMatrix,Matrix.transpose_apply,entry_binding,H20,NormalGram.lift,
    Matrix.map_apply,Rat.coe_castHom,h2Ref,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,Int.cast_pow,Int.cast_ofNat]
'''
        else:
            imports=f"import MUB6Joint.Seed3SharpActual.{key}.Data\nimport MUB6Joint.SharpRawRounded\n"
            op=f"open MUB6Joint.Seed3SharpActual.{key} (targetNum)\nopen SharpRawTensor.Rounded (scaledC scaledC_binding scale)\n"
            numerator="2^10*targetNum i j"
            source="RoundedGramCertificate.realMatrix targetNum (2^40)"
            proof='''  rw [←scaledC_binding targetNum]
  ext i j
  simp only [RoundedCrossProduct.realMatrix,Matrix.transpose_apply,entry_binding,
    RoundedGramCertificate.realMatrix,scaledC,scale]
'''
        h=HEAD.replace("import Lean.Util",imports+"import Lean.Util")+f"namespace {mod}\n"+op
        h+=f"def columns : Fin {n}→List ℤ := "+lean_lists(cols)+"\n"
        h+=f"theorem lengths : ∀ j,(columns j).length={k} := by decide +kernel\n"
        h+=f"theorem entry_binding (i : Fin {k}) : ∀ j : Fin {n}, (columns j).getD i.val 0={numerator} := by\n  fin_cases i <;> decide +kernel\n"
        h+=f"theorem source_matrix : (RoundedCrossProduct.realMatrix (k:={k}) columns (2^50))ᵀ = {source} := by\n"+proof
        h+=AUDIT%"``source_matrix"+f"end {mod}\n"
        put("Reference"+key,mod,h,[])
    for g in t["groups"]:
        pref=f'G{g["group"]:02}';ns=f"{NS}.{pref}"
        readout=ns+".Readout";a=g["A"];c=g["C"]
        h=HEAD.replace("import Lean.Util",f"import {readout}\nimport Lean.Util")+f"namespace {ns}\n"
        h+="def aRows : Fin 4→List ℤ := "+lean_lists(a["numerator"])+"\n"
        h+="def cRows : Fin 4→List ℤ := "+lean_lists(c["numerator"])+"\n"
        h+='''theorem a_lengths : ∀ i,(aRows i).length=36 := by decide +kernel
theorem c_lengths : ∀ i,(cRows i).length=21 := by decide +kernel
theorem a_binding : ∀ i j,(aRows i).getD j.val 0=aNum i j := by
  intro i
  fin_cases i <;> decide +kernel
theorem c_binding : ∀ i j,(cRows i).getD j.val 0=cNum i j := by
  intro i
  fin_cases i <;> decide +kernel
noncomputable def actualA : Matrix (Fin 4) (Fin 36) ℝ := RoundedCrossProduct.realMatrix aRows aDen
noncomputable def actualC : Matrix (Fin 4) (Fin 21) ℝ := RoundedCrossProduct.realMatrix cRows cDen
'''
        h+=f"end {ns}\n"
        put(pref+"Rows",ns+".Rows",h,[])
        for key,cert in [("CW",g["CW"]),("AH2",g["AH2"])]+[(k.upper(),v)for k,v in g["tensors"].items()]:
            mat=reference[key];n=len(mat[0]);k=len(mat)
            A=a if key=="AH2" else c
            an=A["numerator"];ad=A["denominator"]
            cols=list(zip(*mat));rnum=cert["rows"]
            err=F(cert["error"])
            if key=="CW":round_err=err-F(g["C_frob"])*ERR_W
            elif key=="AH2":round_err=err-F(g["A_frob"])*ERR_H2
            else:round_err=err-F(g["C_frob"])*F(r["matrices"][key.lower()]["physical_projected_error_bound"])
            masses=[sum((sum(x*y for x,y in zip(row,col))-ad*rnum[i][j])**2 for j,col in enumerate(cols))for i,row in enumerate(an)]
            assert round_err>=0 and F(sum(masses),(ad*Q)**2)<=round_err**2,(pref,key)
            mod=ns+"."+key+"Product";rmod=f"{NS}.Reference.{key}";gmod=ns+"."+key
            h=HEAD.replace("import Lean.Util",f"import {rmod}\nimport {gmod}\nimport {ns}.Rows\nimport Lean.Util")+f"namespace {mod}\n"
            h+=f"open {ns} ({'aRows aDen a_lengths actualA' if key=='AH2' else 'cRows cDen c_lengths actualC'})\n"
            h+=f"open {rmod} (columns lengths source_matrix)\nopen {gmod} (cert)\n"
            ar='a' if key=='AH2' else 'c'
            h+=f"def roundError : ℚ := {rat(round_err)}\n"
            for i,mm in enumerate(masses):
                h+=f"theorem mass{i} : (∑ j, (RoundedCrossProduct.errorEntry {ar}Rows columns cert.toCert.numerator {ar}Den {i} j)^2)={mm} := by decide +kernel\n"
            h+=f'''def rowMass : Fin 4→ℤ := ![{','.join(map(str,masses))}]
theorem mass_binding (i : Fin 4) :
    (∑ j,(RoundedCrossProduct.errorEntry {ar}Rows columns cert.toCert.numerator {ar}Den i j)^2)=rowMass i := by
  fin_cases i
  · exact mass0
  · exact mass1
  · exact mass2
  · exact mass3
theorem error_mass :
    ((∑ i,∑ j,(RoundedCrossProduct.errorEntry {ar}Rows columns cert.toCert.numerator {ar}Den i j)^2:ℤ):ℚ)
      ≤(roundError*((({ar}Den:ℚ))*(2:ℚ)^50))^2 := by
  simp_rw [mass_binding]
  decide +kernel
theorem product_op : Op ({'actualA' if ar=='a' else 'actualC'} *
    (RoundedCrossProduct.realMatrix (k:={k}) columns (2^50))ᵀ-
    RoundedGramCertificate.realMatrix cert.toCert.numerator (2^50)) (roundError:ℝ) := by
  intro x
  exact RoundedCrossProduct.rounded_product_bound_rat {ar}Rows columns cert.toCert.numerator {ar}_lengths lengths
    (by decide +kernel) (by norm_num) roundError (by decide +kernel) x error_mass
'''
            h+=AUDIT%"``product_op"+f"end {mod}\n"
            put(pref+key+"Product",mod,h,[pref+"Rows","Reference"+key])
    (out/"manifest.json").write_text(json.dumps({"scope":"all weighted reference product exact rounding candidate; actual readout and true bound transport separate","target_packet_sha256":sha(target_plan),"numeric_gram_manifest_sha256":sha(numeric/"manifest.json"),"modules":reg},indent=2)+"\n")
    print("emitted",len(reg),"reference product source modules")
if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    for k in ("target","raw","packet","gram","numeric","out"):a.add_argument(k,type=Path)
    p=a.parse_args();emit(p.target,p.raw,p.packet,p.gram,p.numeric,p.out)
