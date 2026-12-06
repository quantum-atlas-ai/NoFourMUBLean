"""Emit exact list-Gram checks for the original projected sharp-normal tensors.

The numeric packet supplies proposals. The generated theorems prove only
the operator norm of the rounded integer matrices, and do not assert
the true physical tensors equal those matrices.
"""
import argparse
import gzip
import hashlib
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from check_sharp_normal_tensors import interval

DEN = 2**40
DELTA = F(1,2**30)
ERROR = F(1,10**7)
BUDGETS = {"c":F("1.71255"),"d":F("3.1177"),"a2":F("2.084")}


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def rational_text(a):
    return f"({a.numerator} / {a.denominator} : ℚ)"


def lean_lists(m):
    return "!["+ ",\n  ".join("["+",".join(map(str,row))+"]" for row in m)+"]"


def certificate(values, total, shift_gap=F(1,10**6)):
    bounds=[[interval(e) for e in row] for row in values]
    n=len(bounds[0]); m=len(bounds)
    assert m==21 and all(len(row)==n for row in bounds)
    rows=[[round((lo+hi)*DEN/2) for lo,hi in row] for row in bounds]
    rad=[[max(abs(lo-F(x,DEN)),abs(hi-F(x,DEN))) for (lo,hi),x in zip(row,nums)]
         for row,nums in zip(bounds,rows)]
    mass=sum(x*x for row in rad for x in row)
    assert mass<=ERROR**2
    c=total-ERROR
    s=c-shift_gap
    gram=[[F(dot(x,y),DEN**2) for y in rows] for x in rows]
    target=[[s*s*(i==j)-gram[i][j] for j in range(m)] for i in range(m)]
    L=[[F(int(i==j)) for j in range(m)] for i in range(m)]
    diag=[]
    for j in range(m):
        q=target[j][j]-sum(L[j][k]**2*diag[k] for k in range(j))
        assert q>0
        diag.append(q)
        for i in range(j+1,m):
            L[i][j]=(target[i][j]-sum(L[i][k]*L[j][k]*diag[k] for k in range(j)))/q
    def factor(x,d):
        t=x*x*d*DEN**2
        q=isqrt(t.numerator//t.denominator)
        return q if x>=0 else -q
    factors=[[factor(x,diag[j]) for j,x in enumerate(row)] for row in L]
    defect=max(abs(gram[i][j]+F(dot(factors[i],factors[j]),DEN**2)-(s*s if i==j else 0))
               for i in range(m) for j in range(m))
    assert defect <= DELTA
    assert s*s+m*DELTA<=c*c
    return rows,factors,s,c,mass,defect


def source(name, rows, factors, s, c, packet_sha):
    n=len(rows[0]); m=len(rows)
    namespace=f"MUB6Joint.Seed3SharpGram.{name}"
    head=f'''import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRoundedGramList
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open RoundedGramCertificate NormalGram.Seed0
namespace {namespace}

/-- Original interval packet SHA256 {packet_sha}. This bounds the rounded
numerical matrix only; physical error binding is a separate obligation. -/
def numeratorRows : Fin {m} → List ℤ := {lean_lists(rows)}
def factorRows : Fin {m} → List ℤ := {lean_lists(factors)}
def cert : ListCertificate {m} {n} := ⟨numeratorRows,factorRows,{DEN},{rational_text(s)},{rational_text(c)},{rational_text(DELTA)}⟩
theorem lengths : cert.rowLengths := by decide +kernel
theorem scalar : cert.toCert.scalarCheck := by decide +kernel
'''
    blocks=[]
    for i in range(m):
        blocks.append(f"theorem entries{i:02} : ∀ j : Fin {m}, cert.entryCheck {i} j := by decide +kernel")
    tail=f'''
theorem entries : ∀ i j, cert.entryCheck i j := by
  intro i
  fin_cases i
'''+''.join(f"  · exact entries{i:02}\n" for i in range(m))+f'''
theorem rounded_bound (x : Fin {n} → ℝ) :
    length (realMatrix cert.toCert.numerator cert.toCert.denominator *ᵥ x) ≤ (cert.c:ℝ)*length x :=
  cert.toCert.operator_bound scalar (cert.checked lengths entries) x
#print axioms rounded_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``rounded_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {namespace}
'''
    return head+'\n'.join(blocks)+tail


def emit(packet_file, out):
    packet=json.loads(gzip.decompress(packet_file.read_bytes()))
    assert packet["seed"]==3
    digest=hashlib.sha256(packet_file.read_bytes()).hexdigest()
    out.mkdir(parents=True,exist_ok=True)
    meta={"packet_sha256":digest,"scope":"rounded projected matrix and packet interval arithmetic; no true physical operator bound claim",
          "matrices":{}}
    for key, total in BUDGETS.items():
        rows,factors,s,c,mass,defect=certificate(packet["projected"][key],total)
        name=key.upper()
        path=out/(name+".lean")
        path.write_text(source(name,rows,factors,s,c,digest))
        meta["matrices"][key]={"width":len(rows[0]),"numerator_rows":len(rows),"entry_count":len(rows)*len(rows[0]),
            "scale":DEN,"bound":str(c),"total_budget":str(total),
            "interval_error_budget":str(ERROR),"interval_error_squared":str(mass),"gram_s":str(s),"gram_delta":str(DELTA),
            "max_gram_defect":str(defect),"source_sha256":hashlib.sha256(path.read_bytes()).hexdigest()}
        print(key,float(c),float(mass),float(defect),flush=True)
    (out/"packet.json").write_text(json.dumps(meta,indent=2)+"\n")
    return meta


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    emit(args.packet,args.output)
