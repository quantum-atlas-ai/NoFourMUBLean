"""Exact op-norm reference certs for true tangent U and phase Hessian H2.

Transposed reference Gram certificates keep U/H2 row dimension 4 or 16;
W uses its original 21×30 orientation. The physical error premises are
checked separately.
"""
import argparse, gzip, hashlib, json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from plan_sharp_actual_tensor_bounds import mid, Q
from emit_sharp_actual_tensor_certificates import lean_lists, rat

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def certificate(rows,c,gap):
    n=len(rows)
    s=c-gap;delta=F(1,2**40)
    assert s*s+n*delta<=c*c
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    gram=[[F(dot(a,b),Q*Q)for b in rows]for a in rows]
    A=[[s*s*(i==j)-gram[i][j]for j in range(n)]for i in range(n)]
    L=[[F(i==j)for j in range(n)]for i in range(n)];D=[]
    for j in range(n):
        d=A[j][j]-sum(L[j][k]**2*D[k]for k in range(j)); assert d>0,(j,float(d))
        D.append(d)
        for i in range(j+1,n):
            L[i][j]=(A[i][j]-sum(L[i][k]*L[j][k]*D[k]for k in range(j)))/d
    def fac(v,d):
        z=v*v*d*Q*Q;t=isqrt(z.numerator//z.denominator);return t if v>=0 else -t
    factors=[[fac(L[i][j],D[j])for j in range(n)]for i in range(n)]
    defect=max(abs(gram[i][j]+F(dot(factors[i],factors[j]),Q*Q)-s*s*(i==j))for i in range(n)for j in range(n))
    assert defect<=delta
    return factors,s,delta,defect

def emit(packet,out):
    data=json.load(gzip.open(packet,'rt'))["source_matrices"]
    out.mkdir(parents=True,exist_ok=True);meta={}
    for name,budget,error,gap in (("U",F("1.000000001"),F(1,2**41),F(1,2**33)),
                                  ("H2",F("1.394428"),F(1,2**32),F(1,2**30)),
                                  ("W",F("1.3684009"),F(1,10**9),F(1,2**30))):
        src=data[name];rows=[[round(mid(x)*Q)for x in r]for r in src]
        if name!="W":rows=list(map(list,zip(*rows)))
        width=30 if name=="W" else 36
        assert all(len(r)==width for r in rows)
        n=len(rows);factors,s,delta,defect=certificate(rows,budget-error,gap)
        ns=f"MUB6Joint.Seed3SharpSourceNorm.{name}"
        code=f'''import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRoundedGramList
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Matrix QatlibOpenQuestions.MUB6.SeedAtlas
open RoundedGramCertificate NormalGram.Seed0
namespace {ns}
def cert : ListCertificate {n} {width} := ⟨{lean_lists(rows)},{lean_lists(factors)},2^50,{rat(s)},{rat(budget-error)},{rat(delta)}⟩
theorem lengths : cert.rowLengths := by decide +kernel
theorem scalar : cert.toCert.scalarCheck := by decide +kernel
theorem entries : ∀ i j, cert.entryCheck i j := by decide +kernel
theorem rounded_bound : Op (realMatrix cert.toCert.numerator cert.toCert.denominator) (cert.c:ℝ) :=
  cert.toCert.operator_bound scalar (cert.checked lengths entries)
run_cmd do
  for ax in ← Lean.collectAxioms ``rounded_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {ns}
'''
        p=out/(name+'.lean');p.write_text(code)
        meta[name]={"module":ns,"source_sha256":sha(p),"bound":str(budget),"actual_error":str(error),"ref_bound":str(budget-error),"defect":str(defect)}
    (out/'manifest.json').write_text(json.dumps({"scope":"rounded reference source U/H2/W norms; true physical binding pending","packet_sha256":sha(packet),"modules":meta},indent=2)+'\n')
    print(meta)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('packet',type=Path);p.add_argument('out',type=Path)
    a=p.parse_args();emit(a.packet,a.out)
