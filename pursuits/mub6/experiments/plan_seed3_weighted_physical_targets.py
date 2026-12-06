"""Exact preflight for all original Seed3 weighted polynomial caps.

Use the original exact corner readout C=Mth^-1 L X and already proposed
physical raw/projection bounds, not the captured Arb matrix as a true matrix.
Round only reference matrices; save exact rational errors and Gram factors.
The original cap membership PSD and side-sign consumers are separate.
"""
import argparse
import gzip
import hashlib
import itertools
import json
import math
import re
from fractions import Fraction as F
from pathlib import Path

from atlas_affine_transfers import read_atlas, read_dyadic, inverse, matmul
from check_sharp_normal_tensors import interval
from plan_sharp_actual_tensor_bounds import (
    frame_exact, round_box, cprod, neg, mul, summ, Q, QH,
    ERR_H, ERR_W, ERR_H2, ceil_sqrt_rational, mid,
)
from emit_sharp_source_norms import certificate

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.load(gzip.open(p,"rt"))
def upper(v):return interval(v)[1]
def ceil(q,scale):
    v=q*scale;return F(-(-v.numerator//v.denominator),scale)
def sqmass(A):return sum(x*x for row in A for x in row)
def norm_frob(A):return ceil_sqrt_rational(sqmass(A),2**40)
def matrix_from_hex(xs,n):return [[read_dyadic(x) for x in xs[i*n:(i+1)*n]]for i in range(n)]
def review_matrix(rows):
    den=math.lcm(*(x.denominator for r in rows for x in r))
    return {"numerator":[[int(x*den)for x in r]for r in rows],"denominator":den}

def corner_readout(rows,cols,op):
    """Original signed row/column permutation under g; four corner cross ratios."""
    assert op in ("id","conj","T","conjT"),op
    trans=op in ("T","conjT");sign=-1 if op in ("conj","conjT")else 1
    out=[]
    for i,j in itertools.product(rows[1:],cols[1:]):
        a=[0]*36
        for r,c,s in [(i,j,1),(i,cols[0],-1),(rows[0],j,-1),(rows[0],cols[0],1)]:
            if trans:r,c=c,r
            a[6*r+c]+=sign*s
        out.append(a)
    return out

def rounded_product(A,Bnum,den):
    """Exact A*(Bnum/den), then rounded 50bit data with exact mass."""
    ac=review_matrix(A);an=ac["numerator"];ad=ac["denominator"]
    cols=list(zip(*Bnum))
    exact=[[sum(x*y for x,y in zip(a,b))for b in cols]for a in an]
    totalden=ad*den
    nums=[[round(F(x*Q,totalden))for x in row]for row in exact]
    mass=F(sum((x*Q-y*totalden)**2 for rr,ss in zip(exact,nums)for x,y in zip(rr,ss)),
           (Q*totalden)**2)
    return nums,ceil_sqrt_rational(mass,2**40)

def reference_certificate(rows,err,original,slack=F(1,10**5)):
    """Exact spectral reference proof plus physical and rounding error."""
    total=ceil(original,10**9)+slack
    for _ in range(8):
        c=total-err
        try:
            fac,s,delta,defect=certificate(rows,c,F(1,2**30))
            return {"rows":rows,"factor":fac,"denominator":Q,"s":str(s),"c":str(c),
             "delta":str(delta),"defect":str(defect),"error":str(err),"bound":str(total)}
        except AssertionError:
            total+=slack;slack*=2
    raise ValueError("spectral target failed")

def amplitude_bound(A,Z):
    values=[cprod((w1,neg(w2)),Z)for w1,w2 in A]
    re,im=zip(*values)
    a=sum((abs(x)+r)**2 for x,r in re)
    c=sum((abs(x)+r)**2 for x,r in im)
    cross=summ(mul(x,y) for x,y in values)
    b=abs(cross[0])+cross[1]
    def ok(q):return q*q>=a and q*q>=c and (q*q-a)*(q*q-c)>=b*b
    scale=2**30;lo=0;hi=math.ceil(ceil_sqrt_rational(a+c)*scale)+1
    assert ok(F(hi,scale))
    while hi-lo>1:
        m=(hi+lo)//2
        if ok(F(m,scale)):hi=m
        else:lo=m
    return F(hi,scale)

def build(atlas,capdata,packet,plan,mono,gram,frame):
    orig=read_atlas(atlas);seed=orig["seeds"][3]
    src=packet["source_matrices"]
    X=[[a[0]for a in r]for r in frame_exact(frame)]
    H=[[tuple(round_box(x,QH,ERR_H) for x in z) for z in r]for r in src["H"]]
    z=[cprod(H[i][k],(H[j][k][0],neg(H[j][k][1])))for i,j in itertools.combinations(range(6),2)for k in range(6)]
    W0=[[round(mid(x)*Q)for x in row]for row in src["W"]]
    H20=[[round(mid(x)*Q)for x in row]for row in src["H2"]]
    matrices={}
    for key,p in plan["matrices"].items():
        text=(gram/(key.upper()+".lean")).read_text().split("def numeratorRows")[1].split(":=")[1].split("def factorRows")[0]
        vals=list(map(int,re.findall(r"-?\d+",text)))
        n=p["width"];assert len(vals)==21*n
        matrices[key]=[vals[i*n:(i+1)*n]for i in range(21)]
    r=F(mono["ra"]);tau=upper(packet["scalar"]["tau"])
    u=x=F("1.000000001");beta=F("1.394428");base=u*r+beta*r*r/2
    output={}
    for row in capdata["rows"]:
        gi=row["group"];g=seed["transfers"][gi];target=orig["seeds"][g["target"]]
        assert (g["rows"],g["cols"],g["g"],g["wind"])==(row["rows"],row["cols"],row["operation"],row["wind"])
        if gi not in output:
            L=corner_readout(g["rows"],g["cols"],g["g"])
            M=matrix_from_hex(target["Mth"],4);A=matmul(inverse(M),L);C=matmul(A,X)
            ca=norm_frob(C);aa=norm_frob(A);wphys=ca*ERR_W
            cw_num,cw_round=rounded_product(C,W0,Q)
            cw=reference_certificate(cw_num,wphys+cw_round,upper(row["cw"]),F(1,10**6))
            # Compute each exact midpoint without intermediate rounding.
            wc=matmul(C,[[F(x,Q)for x in r0]for r0 in W0])
            wb=[[(v,wphys)for v in rr]for rr in wc]
            amps=[amplitude_bound([(v[i//6],v[15+i//6])for v in wb],zz)for i,zz in enumerate(z)]
            T={}
            for key,nums in matrices.items():
                out,round_err=rounded_product(C,nums,2**40)
                err=ca*F(plan["matrices"][key]["physical_projected_error_bound"])+round_err
                T[key]=reference_certificate(out,err,upper(row["bounds"][key]))
            out,round_err=rounded_product(A,H20,Q)
            hnorm=reference_certificate(out,aa*ERR_H2+round_err,upper(row["hnorm"]),F(1,10**6))
            L3a=F(0);L5=F(0)
            for amp,m in zip(amps,mono["terms"]):
                t=F(m["curv"]);s=F(m["velocity"])+r*t;dn=F(m["normal"])
                L3a+=amp*dn*(s**3+3*t*s)
                L5+=amp*(s**5+10*t*s**3+15*t*t*s)
            L3=ceil_sqrt_rational(24*F(cw["bound"])**2)
            cc,dd,aa2,t3,t4=(F(T[k]["bound"])for k in ("c","d","a2","t3","t4"))
            b0=t3*r**3/6+t4*r**4/24+L5*r**5/120
            k0=cc*r+aa2*r*r/2+L3a*r**3/6
            nd=dd+L3*x*x*base
            t0=b0+k0*tau+nd*tau*tau/2+L3*x**3*tau**3/6
            output[gi]={"group":gi,"target":g["target"],"operation":g["g"],"rows":g["rows"],"cols":g["cols"],"wind":g["wind"],
               "target_frame":review_matrix(M),"corner_readout":L,"A":review_matrix(A),"C":review_matrix(C),
               "C_frob":str(ca),"A_frob":str(aa),"CW":cw,"AH2":hnorm,"tensors":T,"amp":[str(v)for v in amps],
               "L3":str(L3),"L3a":str(L3a),"L5":str(L5),"b0":str(b0),"k0":str(k0),"normal_second":str(nd),"T0":str(t0),"caps":[]}
        out=output[gi];cap=seed["caps"]["caps"][row["cap"]]
        sval=read_dyadic(cap["s"]) if isinstance(cap["s"],str)else F(cap["s"])
        tr=read_dyadic(target["r"])
        margin=tr*(1-ceil_sqrt_rational(sval))-F(out["AH2"]["bound"])*upper(row["delta2"])/2-F(out["T0"])
        assert margin>0,(row["cap"],float(margin))
        out["caps"].append({"cap":row["cap"],"s":str(sval),"delta2":str(upper(row["delta2"])),"target_r":str(tr),
                            "margin":str(margin),"margin_approx":float(margin)})
        print("cap",row["cap"],"group",gi,"T0",float(F(out["T0"])),"strict preflight margin",float(margin),flush=True)
    return {"scope":"exact reference Gram, true physical error transport proposals and numerical cap strict margin using original delta2 endpoint; no Lean transfer or side-sign proof",
            "seed":3,"r":str(r),"tau":str(tau),"groups":list(output.values()),"cap_count":sum(len(g["caps"])for g in output.values())}

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("atlas","capdata","packet","plan","mono","gram","frame","out"):p.add_argument(k,type=Path)
    a=p.parse_args();result=build(a.atlas,json.loads(a.capdata.read_text()),read(a.packet),read(a.plan),json.loads(a.mono.read_text()),a.gram,a.frame)
    result["input_sha256"]={k:sha(getattr(a,k))for k in ("atlas","capdata","packet","plan","mono","frame")}
    a.out.write_bytes(gzip.compress(json.dumps(result,separators=(",",":")).encode(),mtime=0))
    print("total groups",len(result["groups"]),"caps",result["cap_count"],sha(a.out))
