"""Split a raw-jet integer error mass into independent exact row lemmas."""
import argparse,hashlib,json,re
from pathlib import Path
PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6."
ROOT="QatlibOpenQuestions.MUB6.SeedAtlas."
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def generate(data,checks,out,seed,kind):
    stage={3:"Third",4:"Fourth"}[kind];dim=4**kind;tag=f"SeedAtlasSeed{seed:04}Raw{stage}";ns=f"{ROOT}FirstHessian.Seed{seed}.Raw{stage}"
    text=data.read_text();x=text[text.index("def errorNum"):text.index("def pair",text.index("def errorNum"))]
    rows=[[int(v.strip())for v in r.split(",")]for r in re.findall(r"!\[([\d,\s]+)\]",x)]
    assert len(rows)==30 and all(len(r)==dim for r in rows)
    totals=[sum(z*z for z in r)for r in rows]
    orig=checks.read_text();m=re.search(r'theorem mass_checked : \(∑ i, ∑ j, errorNum i j\^2\)\*\((\d+):ℤ\)\^2 ≤\s+(\d+)\^2\*\(roundingScale\*coefficientScale\)\^2 := by decide \+kernel',orig)
    assert m
    den,num=map(int,m.groups());assert num>0 and den>0
    out.mkdir(parents=True,exist_ok=True);jobs=[]
    def put(t,s):
        f=out/(t+".lean");f.write_text(s);jobs.append(dict(module=PREFIX+t,source_sha256=sha(f)))
    header=f"""import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open NormalGram (K)
"""
    end=f"\nend {ns}\n"
    batches=[]
    for lo in range(0,30,3):
        t=tag+f"MassRows{lo:02}";batches.append(t)
        s=f"module\npublic import {PREFIX}{tag}Data\n"+header
        for i in range(lo,lo+3):
            s+=f"theorem massRow{i:02} : (∑ j : Fin {dim},errorNum {i} j^2) = {totals[i]} := by decide +kernel\n"
        put(t,s+end)
    s="module\n"+"".join(f"public import {PREFIX}{t}\n" for t in batches)+"import Mathlib.Tactic.FinCases\n"+header
    s+="def rowTotals : K → ℤ := !["+", ".join(map(str,totals))+"]\n"
    s+=f"""theorem row_mass (i : K) : (∑ j : Fin {dim},errorNum i j^2)=rowTotals i := by
  fin_cases i
"""
    s+="".join(f"  · exact massRow{i:02}\n"for i in range(30))
    s+=f"""
/-- The exact original mass, without reducing the large nested matrix in one kernel decision. -/
theorem mass_bound : (∑ i,∑ j,errorNum i j^2)*({den}:ℤ)^2 ≤
    {num}^2*(roundingScale*coefficientScale)^2 := by
  have eq : (∑ i,∑ j,errorNum i j^2) = ∑ i,rowTotals i :=
    Finset.sum_congr rfl (fun i _ => row_mass i)
  calc
    _ = (∑ i,rowTotals i)*({den}:ℤ)^2 := congrArg (fun q : ℤ => q*({den}:ℤ)^2) eq
    _ ≤ _ := by decide +kernel
#print axioms mass_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``mass_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
"""+end
    put(tag+"Mass",s)
    s=orig.replace("module\n","module\npublic import "+PREFIX+tag+"Mass\n",1)
    s=s.replace(m[0],m[0].replace("by decide +kernel","mass_bound"))
    put(tag+"Checks",s)
    manifest=dict(seed=seed,kind=kind,data_sha256=sha(data),original_checks_sha256=sha(checks),exact_mass=str(sum(totals)),modules=jobs)
    (out/"mass-manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    return manifest
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("data",type=Path);p.add_argument("checks",type=Path);p.add_argument("out",type=Path);p.add_argument("--seed",type=int,required=True);p.add_argument("--kind",type=int,choices=[3,4],required=True)
    a=p.parse_args();print(json.dumps(generate(a.data,a.checks,a.out,a.seed,a.kind),indent=2))
