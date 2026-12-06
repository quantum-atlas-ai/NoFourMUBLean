"""Independently check the exact projected-cubic/quartic packet arithmetic.

No NumPy or proposal generator. The physical inverse transport and jet
identities remain explicit Lean obligations, even after this check succeeds.
"""
import argparse
from fractions import Fraction as F
import gzip
import hashlib
from itertools import product
import json
from pathlib import Path

from verify_seed_c1_direct_packet import load_verify, need, table, FRAME, PAIRS


def load(p):return json.loads(gzip.decompress(p.read_bytes()))

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def nonneg_sqrt_bound(v,s,label):
    q=F(v);need(q>=0 and q*q>=s,label);return q


def gram(c,m,n):
    q=c["scale"]
    need(q==2**20,"Gram scale")
    a=table(c["numerator"],m,n,"Gram matrix")
    f=table(c["factor"],m,m,"Gram factor")
    s,d,b=map(F,[c[k] for k in ("s","delta","bound")])
    err=max(abs(F(sum(a[i][k]*a[j][k] for k in range(n))+
                  sum(f[i][k]*f[j][k] for k in range(m)),q*q)-(s*s if i==j else 0))
            for i,j in product(range(m),repeat=2))
    need(s>0 and d==err and b>=0 and s*s+m*d<=b*b,"Gram bound")
    return a,b


def check_left(base,bundle,p):
    R=table(bundle["gram"]["reference_scaled_4096"],30,21,"reference")
    L,lb=gram(p["L"],21,21)
    q=2**20;ws=q*4096
    need(p["W0_scale"]==ws,"left proposal scale")
    w=table(p["W0_num"],21,30,"left proposal")
    for i,j in product(range(21),range(30)):
        need(w[i][j]==sum(L[i][k]*R[j][k]for k in range(21)),"left L*reference transpose")
    wr,wb=gram(p["W0_round"],21,30)
    err=nonneg_sqrt_bound(p["W0_round_error"],
        sum((F(w[i][j],ws)-F(wr[i][j],q))**2 for i,j in product(range(21),range(30))),"left rounding")
    wbound=F(p["W0_bound"]);need(wbound==wb+err,"left proposal norm")
    defect=nonneg_sqrt_bound(p["left_defect"],sum(
        (F(sum(w[i][k]*R[k][j]for k in range(30)),ws*4096)-int(i==j))**2
        for i,j in product(range(21),repeat=2)),"left reference defect")
    delta=nonneg_sqrt_bound(p["A_error"],F(base["residuals"]["jacobian_frob_square"]),"reference Frobenius error")
    W=F(base["lower"]["W"])
    e=F(p["W_error"])
    need(e==(defect+wbound*delta)*W+lb*delta,"canonical left perturbation scalar")
    return w,ws,e


def check_quartic(base,raw4):
    a,ab=gram(raw4["raw"],30,256)
    d=base["data"];U,H,D=d["u_num"],d["h_num"],d["den"];q=2**20
    S,W,R=d["second_num"],d["weight_num"],d["radius_num"]
    den=D**4*2**62
    maxerr=F(0);mass=F(0)
    # Independently expand the six ordered Hessian placements and three pairings.
    pairings=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
    pairs=[(i,j)for i in range(4)for j in range(i+1,4)]
    for i in range(30):
        l,r=PAIRS[i%15]
        for j,ix in enumerate(product(range(4),repeat=4)):
            mid=0;rad=0
            for k in range(6):
                v=[U[l*6+k][x]-U[r*6+k][x]for x in ix]
                def h(a,b):return H[l*6+k][4*ix[a]+ix[b]]-H[r*6+k][4*ix[a]+ix[b]]
                quartic=v[0]*v[1]*v[2]*v[3]
                quad=sum(h(*p)*h(*t)for p,t in pairings)*D**2
                mixed=sum(h(x,y)*v[z]*v[t]for x,y in pairs for z,t in [tuple(p for p in range(4)if p not in (x,y))])*D
                # Source fourth real/imaginary terms, converted to -z and i*z.
                x=quad-quartic;y=-mixed
                mid+=S[i][k]*x+W[i][k]*y;rad+=2**13*R[i][k]*(abs(x)+abs(y))
            e=F(abs(mid*q-a[i][j]*den)+rad*q,den*q)
            maxerr=max(maxerr,e);mass+=e*e
    need(F(raw4["entry_error"])==maxerr,"fourth max entry error")
    err=nonneg_sqrt_bound(raw4["frob_error"],mass,"fourth Frobenius error")
    return a,ab,err


def check_projected(p,raw,rawbound,rawerror,w,ws,we,W):
    a,ab=gram(p["projected"],21,len(raw[0]))
    q=2**20
    rounding=nonneg_sqrt_bound(p["round_error"],sum(
        (F(sum(w[i][k]*raw[k][j]for k in range(30)),ws*q)-F(a[i][j],q))**2
        for i,j in product(range(21),range(len(raw[0])))),"projected rounding")
    need(F(p["raw_bound"])==rawbound and F(p["raw_error"])==rawerror,"raw input binding")
    return ab+rounding+W*rawerror+we*rawbound


def verify(base,bundle,p):
    need(base["seed"]==bundle["seed"]==p["seed"],"seed")
    W=F(base["lower"]["W"]);d=base["direct"];c=base["cubic"]
    w,ws,we=check_left(base,bundle,p["left"])
    t3=check_projected(p["third"],c["rounded"],F(c["spectral_bound"]),F(c["frob_bound"]),w,ws,we,W)
    ar,ab,ae=check_quartic(base,p["raw4"])
    t4=check_projected(p["fourth"],ar,ab,ae,w,ws,we,W)
    a,b=F(d["u"]),F(d["beta"])
    a0=F(base["tangent"]["op"]);da=F(base["tangent"]["proposal_gap"])
    b0=FRAME*F(base["hessian"]["op"]);db=F(base["hessian"]["proposal_gap"])
    v3=F(c["direction_perturbation"])
    v4=W*(7*da*sum(a**i*a0**(3-i) for i in range(4))+
           F(21,2)*db*(b+b0)+30*(da*(a+a0)*b+a0*a0*db))
    need(F(p["third_variation"])==v3 and F(p["fourth_variation"])==v4,"direction perturbation")
    z=p["direct"]
    for k in ("r","budget","gapP","gapU","u","x","beta","l5"):
        need(F(z[k])==F(d[k]),"unchanged direct scalar "+k)
    t3z,t4z,l5=map(F,[z[k] for k in ("t3","t4","l5")])
    need(t3z>=t3+v3 and t4z>=t4+v4,"projected jet bounds")
    r,bu,gp,gu=map(F,[z[k]for k in ("r","budget","gapP","gapU")])
    cap=(bu-b*r*r/2-gp-r*gu)/FRAME
    res=t3z*r**3/6+t4z*r**4/24+l5*r**5/120
    need(F(z["tau_cap"])==cap and F(z["residual"])==res,"direct residual")
    if "tau" not in z:
        need(z["passes"] is False,"missing tau");return False
    tau=F(z["tau"]);rate=W*F(7,2)*FRAME*(a*r+b*r*r/2+FRAME*tau)
    selfmargin=tau-res-rate*tau;phase=bu-(b*r*r/2+FRAME*tau+gp+r*gu)
    need(0<tau<cap and F(z["rate"])==rate and F(z["self_margin"])==selfmargin and F(z["phase_margin"])==phase,"direct margin")
    passed=0<=rate<1 and selfmargin>0 and phase>0
    need(z["passes"] is passed,"passes flag")
    return passed


def load_check(base_path,bundle_path,projected_path,basis_path,atlas_path):
    load_verify(base_path,bundle_path,basis_path,atlas_path)
    p=load(projected_path)
    need(p["source"]=={"base_sha256":sha(base_path),"bundle_sha256":sha(bundle_path)},"source hashes")
    return verify(load(base_path),load(bundle_path),p)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ("base","bundle","projected","basis","atlas"):ap.add_argument(n,type=Path)
    a=ap.parse_args()
    try:passed=load_check(a.base,a.bundle,a.projected,a.basis,a.atlas)
    except (ValueError,KeyError,TypeError,IndexError) as e:ap.exit(1,f"FAIL: {e}\n")
    print("PASS exact projected packet arithmetic; scalar passes =",passed,"(not Lean)")
