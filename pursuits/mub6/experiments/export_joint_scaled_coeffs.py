"""Candidate exact integer factors for the original cached Stage C joint tests.

All coefficients are derived from the original source rational constants and
the finite label radii. The finite arithmetic is exact, not a Lean proof.
"""
import argparse
import hashlib
import json
import math
import re
from fractions import Fraction as F
from pathlib import Path
from export_direct_edge_thresholds import inputs

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read_fields(path,ratkeys,intkeys):
    s=path.read_text();out={}
    for k in ratkeys:
        a=re.findall(rf"^  {k} := \(\((-?\d+) : ℚ\) / (\d+)\)$",s,re.M)
        if len(a)!=1:raise ValueError(f"ambiguous exact source field {k}: {len(a)}")
        out[k]=F(*map(int,a[0]))
    for k in intkeys:
        a=re.findall(rf"^  {k} := (\d+)$",s,re.M)
        if len(a)!=1:raise ValueError(f"ambiguous source field {k}: {len(a)}")
        out[k]=F(a[0])
    return out

def coeffs(numeric):
    c=read_fields(numeric/"Data.lean",
        ("pihi","s6hi","rbar","rFbar","Kbar","E","eps1","epsU"),("Z",))
    c.update(read_fields(numeric/"T2Data.lean",("rHbar","nbar","tcol"),("DT",)))
    pi,s6,rb,rf,K,E,eps1,eU,Z,rH,n,tcol,DT=(c[k] for k in
        ("pihi","s6hi","rbar","rFbar","Kbar","E","eps1","epsU","Z","rHbar","nbar","tcol","DT"))
    eW=(6+E)*eps1+E
    _,_,_,_,_,rows=inputs(numeric);radii=sorted({r[-1] for r in rows})
    a={}
    for sn in radii:
        s=F(sn,2**30)
        a[sn]=dict(
          NJ=4*pi*n,
          Y1=4*s6*pi*n*eW*Z**2 + 4*pi**2*s**2*Z**2*eW,
          Gb=4*pi**2*s**2,
          minYinf=24*pi**2*Z**2*(K*s+rf)**2,
          minY1=24*pi**2*Z**2*(K*s+rb)**2,
          minSY2=8*pi**2*Z*s*rf,
          minSY1=8*pi**2*Z*s*rb,
          minSYinf=4*pi**2*Z*rf**2,
          minSY1sq=4*pi**2*Z*rb**2,
          V=4*pi*s,
          rhsY1=4*s6*pi*s*Z**2*eW)
    sums=sorted({a+b for a in radii for b in radii})
    b={}
    for sn in sums:
        s=F(sn,2**30);dE=24*s6*pi*s*Z**2;t=24*pi**2*Z**2*s**2
        b[sn]=dict(Oy=dE*eU+72*Z**2*eU, Ox=t,
                   Uy=dE*((12+6*eU)*eU/6)+Z**2*6*eU*(12+6*eU)+t*(1+eU),
                   UQNy=t/(6*Z))
    c0=dict(UX=4*pi*rH/DT,Y1=8*pi*rH*tcol*eW*Z**2 + E*(12+E)*Z**2)
    den=math.lcm(*[v.denominator for d in (c0,*a.values(),*b.values()) for v in d.values()])
    assert den>0
    def integer(d):
        r={k:int(v*den) for k,v in d.items()}
        assert all(F(r[k],den)==v and r[k]>=0 for k,v in d.items())
        return r
    ai={k:integer(x) for k,x in a.items()};bi={k:integer(x) for k,x in b.items()};ci=integer(c0)
    # Check exact min normalization and every collected term with independently
    # expanded Fraction formulas. Operands here exercise arithmetic only.
    def eb_orig(s,v):
        NJ,Gb,Y1,Yinf,SY2,SY1,SYinf=v
        return 4*pi*n*NJ+4*s6*pi*n*eW*Z**2*Y1+24*pi**2*Z**2*min(Yinf*(K*s+rf)**2,Y1*(K*s+rb)**2)+4*pi**2*s**2*Gb+4*pi**2*s**2*Z**2*eW*Y1+8*pi**2*Z*s*min(SY2*rf,SY1*rb)+4*pi**2*Z*min(SYinf*rf**2,SY1*rb**2)
    def eb_int(y,v):
        NJ,Gb,Y1,Yinf,SY2,SY1,SYinf=v
        return y["NJ"]*NJ+y["Y1"]*Y1+y["Gb"]*Gb+min(y["minYinf"]*Yinf,y["minY1"]*Y1)+min(y["minSY2"]*SY2,y["minSY1"]*SY1)+min(y["minSYinf"]*SYinf,y["minSY1sq"]*SY1)
    cases=0
    for x in radii:
        for y in radii:
            sa,sb=F(x,2**30),F(y,2**30)
            for k in range(7):
                va=tuple((k+1)*(i+2)**3 if (i+k)%2 else 0 for i in range(7))
                vb=tuple((k+2)*(i+1)**4 if (i+k)%3 else 0 for i in range(7))
                na,nb,ux,edge,Qn,Y1a,Y1b=k*7,k*11,k*43,k*13,k*17,va[2],vb[2]
                for kind in ("O","U"):
                    dE=edge*eU if kind=="O" else edge*((12+6*eU)*eU/6)
                    EE=24*pi**2*Z**2*(sa+sb)**2*(k*19 if kind=="O" else (1+(F(Qn,Z)+6*eU)/6)*edge)
                    def lab(s,v,N):
                        return 4*pi*s*N+4*s6*pi*s*Z**2*(eW*v[2]+6*dE)+eb_orig(s,v)
                    exact=lab(sa,va,na)+lab(sb,vb,nb)+4*pi*rH*ux/DT+8*pi*rH*tcol*eW*Z**2*(Y1a+Y1b)+EE
                    exact+=E*(12+E)*Z**2*(Y1a+Y1b)+(72*Z**2*eU*edge if kind=="O" else edge*Z**2*6*eU*(12+6*eU))
                    def ilab(i,v,N):
                        return eb_int(i,v)+i["V"]*N+i["rhsY1"]*v[2]
                    z=ilab(ai[x],va,na)+ilab(ai[y],vb,nb)+ci["UX"]*ux+ci["Y1"]*(Y1a+Y1b)
                    z+=bi[x+y]["Oy"]*edge+bi[x+y]["Ox"]*(k*19) if kind=="O" else bi[x+y]["Uy"]*edge+bi[x+y]["UQNy"]*Qn*edge
                    assert z==den*exact,(x,y,k,kind)
                    cases+=1
    return dict(scope="exact coefficient arithmetic; generic Lean transport and real pair benchmark pending",
        source_sha256={k:sha(numeric/k) for k in ("Data.lean","T2Data.lean","L2Data.lean")},
        denominator=den,denominator_bits=den.bit_length(),radii=ai,radius_sums=bi,common=ci,exact_arithmetic_cases=cases)

def emit_ball_table(result,seed,out):
    """Emit a finite exact coefficient binding for the generic ScaledBall."""
    pref=f"KernelAtlas.Seed{seed}Check"
    ns=f"NoFourMUBs.{pref}.ScaledJoint"
    phys=f"NoFourMUBs.{pref}.PhysicalPairs"
    keys=("NJ","Y1","Gb","minYinf","minY1","minSY2","minSY1","minSYinf","minSY1sq","V","rhsY1")
    rows=result["radii"]
    def one(row):
        return "(fun i => match i.val with "+ " ".join(f"| {j} => {row[k]}" for j,k in enumerate(keys[:-1]))+f" | _ => {row[keys[-1]]})"
    term="(fun _ => 0)"
    for sn,row in sorted(rows.items(),reverse=True):
        term=f"(if s = {sn} then {one(row)} else {term})"
    text=f"""import {pref}.DirectThreshold.Binding
import KernelAtlas.X.SC175.UpperPairs.ScaledBall
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace {ns}
open NoFourMUBs.KernelAtlas {phys}
open NoFourMUBs.KernelAtlas.ScaledJoint (BallCoeffs BallValid)
open NoFourMUBs.{pref}.DirectThreshold (radii radius_mem)

def denom : ℤ := {result['denominator']}
def ball (s : Nat) : BallCoeffs := {term}
def valid (s : Nat) : Prop :=
  BallValid denom pq tq2 (cfg.Z:ℚ) ((6+pq.E)*pq.eps1+pq.E) ((s:ℚ)/2^30) (ball s)
instance (s : Nat) : Decidable (valid s) := by unfold valid; infer_instance

theorem checked : radii.all (fun s => decide (valid s)) = true := by decide +kernel
theorem valid_for (s : Nat) (hs : s ∈ radii) : valid s :=
  of_decide_eq_true (List.all_eq_true.mp checked s hs)
theorem denominator_positive : 0<denom := by decide +kernel
#print axioms valid_for
run_cmd do
  for ax in ← Lean.collectAxioms ``valid_for do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {{ax}}"
end {ns}
"""
    f=out/Path(*pref.split("."))/"ScaledJoint"/"BallTable.lean"
    f.parent.mkdir(parents=True,exist_ok=True);f.write_text(text)
    return dict(module=pref+".ScaledJoint.BallTable",source_sha256=sha(f))

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("numeric",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--seed",type=int);p.add_argument("--lean-out",type=Path)
    a=p.parse_args();d=coeffs(a.numeric);a.output.parent.mkdir(parents=True,exist_ok=True)
    if a.lean_out:
        if a.seed is None:p.error("--lean-out requires --seed")
        d["ball_module"]=emit_ball_table(d,a.seed,a.lean_out)
    a.output.write_text(json.dumps(d,indent=2)+"\n")
    print("denominator bits",d["denominator_bits"],"radii",len(d["radii"]),"sums",len(d["radius_sums"]),"exact cases",d["exact_arithmetic_cases"])
