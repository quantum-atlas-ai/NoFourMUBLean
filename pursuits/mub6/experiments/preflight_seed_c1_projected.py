"""Candidate sharper cubic/quartic projected C1 bounds.

Propose a rounded rational left inverse from the pinned reference Jacobian.
All operator bound proposals are checked by rational Gram defects; physical
canonical-inverse transport and the multilinear bounds still require Lean.
The original direct phase budget and Jacobian bound are retained.
"""
import argparse
from fractions import Fraction as F
import gzip
import itertools
import json
import math
from pathlib import Path

from preflight_seed_c1_direct import Q, FRAME_BOUND, ROW_PAIRS, rounded_up, sqrt_upper, solve_direct, encode, sha


def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col,strict=True)) for col in cols]
            for row in a for cols in [list(zip(*b,strict=True))]]


def transpose(a):
    return list(map(list,zip(*a,strict=True)))


def gram_upper(data,scale=Q):
    """Rational operator certificate, accepting no unchecked eigenvalue."""
    import numpy as np
    A=np.array(data,dtype=float)/scale
    m,n=A.shape
    s=F(math.floor(1000*float(np.linalg.svd(A,compute_uv=False)[0]))+2,1000)
    c=s+F(1,1000)
    factor=np.rint(scale*np.linalg.cholesky(float(s*s)*np.eye(m)-A@A.T)).astype("int64").tolist()
    defects=[[abs(F(sum(a*b for a,b in zip(data[i],data[j]))+
                   sum(a*b for a,b in zip(factor[i],factor[j])),scale**2)
                  -(s*s if i==j else 0)) for j in range(m)]for i in range(m)]
    delta=max(map(max,defects))
    if s*s+m*delta>c*c:
        raise ValueError("rounded Gram margin not sufficient")
    return {"numerator":data,"scale":scale,"factor":factor,"s":s,"delta":delta,"bound":c}


def raw_quartic(data):
    """The fourth derivative polynomial at the proposed phase directions.

    Uses the raw center Hadamard weight convention: second = -z,
    first = i*z. Thus fourth = -second*(u^4-3 h^2)-first*6 u^2 h.
    """
    U,H,D=data["u_num"],data["h_num"],data["den"]
    W,S,R=data["weight_num"],data["second_num"],data["radius_num"]
    den=2**62*D**4
    rows=[];errors=[]
    for i in range(30):
        a,b=ROW_PAIRS[i%15]
        u=[[U[6*a+k][j]-U[6*b+k][j] for j in range(4)]for k in range(6)]
        h=[[H[6*a+k][j]-H[6*b+k][j] for j in range(16)]for k in range(6)]
        row=[];err=[]
        for x,y,z,v in itertools.product(range(4),repeat=4):
            m=[];t=[]
            for k in range(6):
                A=u[k];B=h[k]
                # real quartic sign: -second times (A^4 - 3 B^2)
                m.append(-A[x]*A[y]*A[z]*A[v]+D**2*(B[4*x+y]*B[4*z+v]+B[4*x+z]*B[4*y+v]+B[4*x+v]*B[4*y+z]))
                t.append(-D*(B[4*x+y]*A[z]*A[v]+B[4*x+z]*A[y]*A[v]+B[4*x+v]*A[y]*A[z]+
                              B[4*y+z]*A[x]*A[v]+B[4*y+v]*A[x]*A[z]+B[4*z+v]*A[x]*A[y]))
            mid=sum(S[i][k]*m[k]+W[i][k]*t[k]for k in range(6))
            rad=2**13*sum(R[i][k]*(abs(m[k])+abs(t[k])) for k in range(6))
            r=round(F(Q*mid,den));row.append(r);err.append(F(abs(Q*mid-r*den)+Q*rad,Q*den))
        rows.append(row);errors.append(err)
    upper=sqrt_upper(sum(e*e for row in errors for e in row),10**6)
    return {"raw":gram_upper(rows),"entry_error":max(map(max,errors)),"frob_error":upper}


def left_proposal(base,bundle):
    """W0=L*Aref^T, with L rational rounded inverse of reference Gram.

    For actual A and W its canonical left inverse, write
    W0-W=(W0*A-I)*W+L*(Aref-A)^T*(I-A*W), where the last projector
    has norm <=1. This identity avoids any trust in floating point inverses.
    """
    import numpy as np
    R=bundle["gram"]["reference_scaled_4096"]
    a=np.array(R,dtype=float)/4096
    L=np.rint(Q*np.linalg.inv(a.T@a)).astype("int64").tolist()
    # exact W0 scale = Q*4096, no rounding in this identity
    w=mm(L,transpose(R));wscale=Q*4096
    lcert=gram_upper(L)
    # rounded W0 for norm only, retain exact W0 for projection
    wr=[[round(F(x*Q,wscale))for x in row]for row in w]
    wc=gram_upper(wr)
    werr=sqrt_upper(sum((F(x,wscale)-F(y,Q))**2 for row,rr in zip(w,wr)for x,y in zip(row,rr)),10**6)
    wbound=wc["bound"]+werr
    res=mm(w,R);scale=wscale*4096
    defect_sq=sum((F(res[i][j],scale)-int(i==j))**2 for i,j in itertools.product(range(21),repeat=2))
    defect=sqrt_upper(defect_sq,10**6)
    delta=sqrt_upper(F(base["residuals"]["jacobian_frob_square"]),10**6)
    W=F(base["lower"]["W"])
    error=(defect+wbound*delta)*W+lcert["bound"]*delta
    return {"L":lcert,"W0_num":w,"W0_scale":wscale,"W0_round":wc,"W0_round_error":werr,
            "W0_bound":wbound,"left_defect":defect,"A_error":delta,"W_error":error}


def projected(raw,raw_error,P):
    """Spectral projection plus the two exact rational error transports."""
    a=raw["numerator"];scale=raw["scale"]
    w=P["W0_num"];ws=P["W0_scale"]
    exact=mm(w,a);den=ws*scale
    rounded=[[round(F(v*Q,den))for v in row]for row in exact]
    error=sqrt_upper(sum((F(v,den)-F(u,Q))**2 for row,rr in zip(exact,rounded)for v,u in zip(row,rr)),10**6)
    cert=gram_upper(rounded)
    # W*true_raw - W0*rounded_raw = W*(true_raw-rounded_raw)+(W-W0)*rounded_raw
    return {"projected":cert,"round_error":error,"raw_error":raw_error,"raw_bound":raw["bound"]}


def generate(base,bundle):
    p=left_proposal(base,bundle)
    c=base["cubic"]
    raw3={"numerator":c["rounded"],"scale":c["scale"],"bound":F(c["spectral_bound"])}
    raw4=raw_quartic(base["data"])
    proj3=projected(raw3,F(c["frob_bound"]),p)
    proj4=projected(raw4["raw"],raw4["frob_error"],p)
    W=F(base["lower"]["W"])
    def upper(o):return o["projected"]["bound"]+o["round_error"]+W*o["raw_error"]+p["W_error"]*o["raw_bound"]
    d=base["direct"];a0=F(base["tangent"]["op"]);da=F(base["tangent"]["proposal_gap"])
    b0=FRAME_BOUND*F(base["hessian"]["op"]);db=F(base["hessian"]["proposal_gap"])
    a,b=F(d["u"]),F(d["beta"])
    # telescoping four first factors, three second-second terms, and
    # six first-first-second terms; raw multilinear constants 7, 7/2, 5.
    var4=W*(7*da*(a**3+a*a*a0+a*a0*a0+a0**3)+F(21,2)*db*(b+b0)+
            30*(da*(a+a0)*b+a0*a0*db))
    var3=F(c["direction_perturbation"])
    t3=rounded_up(upper(proj3)+var3,100)
    t4=rounded_up(upper(proj4)+var4,100)
    direct=solve_direct(*map(F,[d["r"],d["budget"],d["gapP"],d["gapU"]]),W,a,b,t3,t4,F(d["l5"]))
    return {"scope":"candidate exact projection arithmetic; not Lean or independent verification",
            "seed":base["seed"],"left":p,"raw4":raw4,"third":proj3,"fourth":proj4,
            "third_variation":var3,"fourth_variation":var4,"direct":direct}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ("base","bundle","output"):ap.add_argument(n,type=Path)
    a=ap.parse_args()
    base=json.loads(gzip.decompress(a.base.read_bytes()));bundle=json.loads(gzip.decompress(a.bundle.read_bytes()))
    value=generate(base,bundle)
    value["source"]={"base_sha256":sha(a.base),"bundle_sha256":sha(a.bundle)}
    a.output.write_bytes(gzip.compress((json.dumps(value,default=encode,sort_keys=True)+"\n").encode(),mtime=0))
    d=value["direct"]
    print("seed",value["seed"],"W error",float(value["left"]["W_error"]),"t3",d["t3"],"t4",d["t4"],"passes",d["passes"])
