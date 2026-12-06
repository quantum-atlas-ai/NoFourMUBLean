"""Emit exact source-bound raw third/fourth derivative rounding mass certificates.

The rounded matrices are the original packet's already certified Gram tables.
All physical error entries are reconstructed from the same checked tangent and
quadratic source integers; a later Lean replay checks each exact identity.
"""
import argparse,gzip,hashlib,itertools,json
from pathlib import Path
from fractions import Fraction as F
from export_seed_c1_tangent import mat,rational,sha
from preflight_seed_c1_direct import ROW_PAIRS

PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6."
ROOT="QatlibOpenQuestions.MUB6.SeedAtlas."

def generate(base,packet,out,kind):
    b=json.loads(gzip.decompress(base.read_bytes()));p=json.loads(gzip.decompress(packet.read_bytes()))
    assert p["source"]["base_sha256"]==sha(base) and p["seed"]==b["seed"]
    seed=b["seed"];d=b["data"];D=d["den"];U=d["u_num"];H=d["h_num"];W=d["weight_num"];S=d["second_num"];R=d["radius_num"]
    stage="Third" if kind==3 else "Fourth";dim=4**kind;label=stage.lower()
    raw=b["cubic"] if kind==3 else p["raw4"]["raw"];rounded=raw["rounded"] if kind==3 else raw["numerator"];q=raw["scale"]
    assert len(rounded)==30 and all(len(r)==dim for r in rounded)
    den=2**62*D**kind;err=[]
    for i in range(30):
        a,b0=ROW_PAIRS[i%15];u=[[U[6*a+k][j]-U[6*b0+k][j] for j in range(4)] for k in range(6)]
        h=[[H[6*a+k][j]-H[6*b0+k][j] for j in range(16)] for k in range(6)]
        row=[]
        for j,inds in enumerate(itertools.product(range(4),repeat=kind)):
            m=[];t=[]
            for k in range(6):
                A=u[k];B=h[k]
                if kind==3:
                    x,y,z=inds
                    m.append(D*(B[4*x+y]*A[z]+B[4*y+z]*A[x]+B[4*x+z]*A[y]))
                    t.append(-A[x]*A[y]*A[z])
                else:
                    a0,a1,a2,a3=inds
                    m.append(-A[a0]*A[a1]*A[a2]*A[a3]+D**2*(B[4*a0+a1]*B[4*a2+a3]+B[4*a0+a2]*B[4*a1+a3]+B[4*a0+a3]*B[4*a1+a2]))
                    t.append(-D*(B[4*a0+a1]*A[a2]*A[a3]+B[4*a0+a2]*A[a1]*A[a3]+B[4*a0+a3]*A[a1]*A[a2]+
                                 B[4*a1+a2]*A[a0]*A[a3]+B[4*a1+a3]*A[a0]*A[a2]+B[4*a2+a3]*A[a0]*A[a1]))
            mid=sum(S[i][k]*m[k]+W[i][k]*t[k] for k in range(6))
            rad=2**13*sum(R[i][k]*(abs(m[k])+abs(t[k]))for k in range(6))
            assert rounded[i][j]==round(F(q*mid,den))
            row.append(abs(q*mid-rounded[i][j]*den)+q*rad)
        err.append(row)
    bound=F(p[label]["raw_error"]);assert sum(z*z for row in err for z in row)*bound.denominator**2<=bound.numerator**2*(q*den)**2
    out.mkdir(parents=True,exist_ok=True);stem=f"SeedAtlasSeed{seed:04}Raw{stage}";ns=f"{ROOT}FirstHessian.Seed{seed}.Raw{stage}"
    import_stem=f"SeedAtlasSeed{seed:04}ListGramRaw{stage}"
    gram=f"{ROOT}RoundedGramCertificate.Seed{seed:04}.ListRaw{stage}"
    if kind==3:
        order="open CubicDirections (order)\ndef i1 (j : Fin 64) : Fin 4 := (order.symm j).1\ndef i2 (j : Fin 64) : Fin 4 := (order.symm j).2.1\ndef i3 (j : Fin 64) : Fin 4 := (order.symm j).2.2"
        coef="""def mixedNum (i : K) (k : Fin 6) (j : Fin 64) : ℤ :=
  uDen*(hDiff i k (pair (i1 j) (i2 j))*uDiff i k (i3 j) +
        hDiff i k (pair (i2 j) (i3 j))*uDiff i k (i1 j) +
        hDiff i k (pair (i1 j) (i3 j))*uDiff i k (i2 j))
def pureNum (i : K) (k : Fin 6) (j : Fin 64) : ℤ :=
  -(uDiff i k (i1 j)*uDiff i k (i2 j)*uDiff i k (i3 j))
"""
        index_proof="""theorem source_order : ∀ a b c : Fin 4, (order (a,(b,c))).val=16*a.val+4*b.val+c.val := CubicDirections.source_order
"""
    else:
        order="""open QuarticDirections (order)
def i1 (j : Fin 256) : Fin 4 := (order.symm j).1
def i2 (j : Fin 256) : Fin 4 := (order.symm j).2.1
def i3 (j : Fin 256) : Fin 4 := (order.symm j).2.2.1
def i4 (j : Fin 256) : Fin 4 := (order.symm j).2.2.2"""
        coef="""def mixedNum (i : K) (k : Fin 6) (j : Fin 256) : ℤ :=
  let a := i1 j
  let b := i2 j
  let c := i3 j
  let d := i4 j
  let u := uDiff i k
  let h := fun x y => hDiff i k (pair x y)
  show ℤ from -(u a*u b*u c*u d) + uDen^2*(h a b*h c d+h a c*h b d+h a d*h b c)
def pureNum (i : K) (k : Fin 6) (j : Fin 256) : ℤ :=
  let a := i1 j
  let b := i2 j
  let c := i3 j
  let d := i4 j
  let u := uDiff i k
  let h := fun x y => hDiff i k (pair x y)
  show ℤ from -(uDen*(h a b*u c*u d+h a c*u b*u d+h a d*u b*u c+
          h b c*u a*u d+h b d*u a*u c+h c d*u a*u b))
"""
        index_proof="""theorem source_order : ∀ a b c d : Fin 4, (order (a,(b,(c,d)))).val=64*a.val+16*b.val+4*c.val+d.val := QuarticDirections.source_order
"""
    head=f"""module
public import {PREFIX}SeedAtlasSeed{seed:04}QuadraticData
public import {PREFIX}{import_stem}
public import {PREFIX}SeedAtlas{"CubicDirections" if kind==3 else "QuarticDirections"}
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Matrix
namespace {ns}
open NormalGram (K)
open FirstHessian.Seed{seed}
"""
    data=f"""{head}
def roundingScale : ℤ := {q}
def coefficientScale : ℤ := 2^62*uDen^{kind}
def rounded : Matrix K (Fin {dim}) ℤ := {gram}.cert.toCert.numerator
def errorNum : Matrix K (Fin {dim}) ℤ := {mat(err)}
def pair (a b : Fin 4) : Fin 16 := HessianTensorTransport.order (a,b)
{order}
{coef}
def midNum (i : K) (j : Fin {dim}) : ℤ :=
  ∑ k, (secondNum i k*mixedNum i k j+weightNum i k*pureNum i k j)
def radNum (i : K) (j : Fin {dim}) : ℤ :=
  2^13*∑ k, radiusNum i k*(|mixedNum i k j| + |pureNum i k j|)
def errCheck (i : K) (j : Fin {dim}) : Bool :=
  decide (errorNum i j=|roundingScale*midNum i j-rounded i j*coefficientScale|+roundingScale*radNum i j)
theorem pair_source_order : ∀ a b : Fin 4, (pair a b).val=4*a.val+b.val := by decide +kernel
{index_proof}
end {ns}
"""
    jobs=[]
    def write(n,src):
        f=out/(n+".lean");f.write_text(src);jobs.append(dict(module=PREFIX+n,source_sha256=sha(f)))
    write(stem+"Data",data)
    for lo in range(0,30,3):
        batch=f"{stem}Check{lo:02}"
        text=f"""module
public import {PREFIX}{stem}Data
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
"""
        for i in range(lo,lo+3):
            text+=f"theorem row{i:02} : ∀ j : Fin {dim}, errCheck {i} j = true := by decide +kernel\n"
        text+=f"end {ns}\n";write(batch,text)
    imports="".join(f"public import {PREFIX}{stem}Check{lo:02}\n" for lo in range(0,30,3))
    s=f"""module
{imports}import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {ns}
open NormalGram (K)
theorem all_entries (i : K) (j : Fin {dim}) : errCheck i j = true := by
  fin_cases i
"""+''.join(f"  · exact row{i:02} j\n" for i in range(30))+f"""theorem error_binding (i : K) (j : Fin {dim}) :
    errorNum i j=|roundingScale*midNum i j-rounded i j*coefficientScale|+roundingScale*radNum i j :=
  of_decide_eq_true (all_entries i j)
theorem mass_checked : (∑ i, ∑ j, errorNum i j^2)*({bound.denominator}:ℤ)^2 ≤
    {bound.numerator}^2*(roundingScale*coefficientScale)^2 := by decide +kernel
#print axioms error_binding
#print axioms mass_checked
run_cmd do
  for decl in [``error_binding,``mass_checked] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {ns}
"""
    write(stem+"Checks",s)
    m=dict(seed=seed,kind=kind,base_sha256=sha(base),projected_sha256=sha(packet),bound=str(bound),
        coefficient_scale=den,rounding_scale=q,modules=jobs)
    (out/f"raw-{kind}-manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    return m
if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    for x in ("base","packet","out"):a.add_argument(x,type=Path)
    a.add_argument("--kind",type=int,choices=[3,4],required=True)
    k=a.parse_args();print(json.dumps(generate(k.base,k.packet,k.out,k.kind),indent=2))
