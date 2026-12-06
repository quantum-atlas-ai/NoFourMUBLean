"""Prepare raw and projected physical-error budgets for the Seed3 sharp route.

All calculations are exact rational midpoint/radius operations.  The physical
inputs must later be proved to inhabit these same boxes in the Lean kernel.
The emitted result is a numerical finite-certificate proposal, not a proof.
"""
import argparse
import gzip
import hashlib
import itertools
import json
import re
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from check_sharp_normal_tensors import interval

Q=2**50
QH=2**80
QPROJ=2**40
ERR_H=F(1,2**70)
ERR_U=F(1,2**41)
ERR_H2=F(1,2**32)
ERR_W=F(1,10**9)
WNORM=F(141,100)
ZERO=(F(0),F(0))


def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[0],a[1]
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    x,r=a;y,s=b
    return x*y,abs(x)*s+abs(y)*r+r*s
def summ(xs):
    a=ZERO
    for x in xs:a=add(a,x)
    return a
def prod(xs):
    a=(F(1),F(0))
    for x in xs:a=mul(a,x)
    return a
def cprod(a,b):
    return sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))
def mid(a):
    lo,hi=interval(a)
    return (lo+hi)/2
def round_box(a,q,e):return F(round(mid(a)*q),q),e
def load(p):return json.loads(gzip.decompress(p.read_bytes()))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ceil_sqrt_rational(x,scale=2**40):
    v=x*scale*scale
    k=isqrt(v.numerator//v.denominator)
    if F(k*k)<v:k+=1
    return F(k,scale)
def ivec(a,n):
    assert len(a)==n
    return a


def frame_exact(src):
    # Bind exact Lean frozen numerator data, not its rounded interval midpoint.
    text=src.read_text().split("def expanded")[1].split(":=")[1].split("def xnum")[0]
    entries=[int(x)for x in re.findall(r"-?\d+",text)]
    assert len(entries)==36*21
    denom=36*288230376151711744
    return [[(F(entries[21*i+j],denom),F(0))for j in range(21)]for i in range(36)]


def derive(p, predictor, gram_dir, frame_source):
    src=p["source_matrices"]
    H=[[tuple(round_box(x,QH,ERR_H)for x in z)for z in row]for row in src["H"]]
    U=[[round_box(x,Q,ERR_U)for x in row]for row in src["U"]]
    H2=[[round_box(x,Q,ERR_H2)for x in row]for row in src["H2"]]
    X=frame_exact(frame_source)
    for i,row in enumerate(src["X"]):
        for j,box in enumerate(row):
            lo,hi=interval(box)
            assert lo<=X[i][j][0]<=hi
    Wnum=[[round(mid(x)*Q)for x in row]for row in src["W"]]
    pairs=list(itertools.combinations(range(6),2))
    rows=[(i,j,k)for i,j in pairs for k in range(6)]
    z=[cprod(H[i][k],(H[j][k][0],neg(H[j][k][1])))for i,j,k in rows]
    diff=lambda M:[[sub(a,b)for a,b in zip(M[6*i+k],M[6*j+k])]for i,j,k in rows]
    s,t,d=diff(U),diff(H2),diff(X)
    cases={
      "c":list(itertools.product(range(4),range(21))),
      "d":list(itertools.product(range(21),repeat=2)),
      "a2":list(itertools.product(range(4),range(4),range(21))),
      "t3":list(itertools.product(range(4),repeat=3)),
      "t4":list(itertools.product(range(4),repeat=4))}
    result={}
    for key,indices in cases.items():
        raw_src=p["raw"][key] if key in p["raw"] else predictor["matrices"][key]["raw"]
        Rnum=[[round(mid(x)*Q)for x in row]for row in raw_src]
        nn=len(indices)
        assert len(Rnum)==30 and all(len(row)==nn for row in Rnum)
        err=[[ZERO for _ in indices]for _ in range(30)]
        for pi in range(15):
            for c,idx in enumerate(indices):
                accum=[ZERO,ZERO]
                for k in range(6):
                    r=6*pi+k
                    a= s[r];b=lambda i,j:t[r][4*i+j];x=d[r]
                    if key=="c":
                        i,j=idx;poly=(neg(mul(a[i],x[j])),ZERO)
                    elif key=="d":
                        i,j=idx;poly=(neg(mul(x[i],x[j])),ZERO)
                    elif key=="a2":
                        i,j,l=idx;poly=(neg(mul(b(i,j),x[l])),neg(prod((a[i],a[j],x[l]))))
                    elif key=="t3":
                        i,j,l=idx;poly=(neg(summ((mul(b(i,j),a[l]),mul(b(i,l),a[j]),mul(b(j,l),a[i])))),
                            neg(prod(a[i]for i in idx)))
                    else:
                        i,j,l,o=idx
                        poly=(sub(prod(a[i]for i in idx),summ((mul(b(i,j),b(l,o)),mul(b(i,l),b(j,o)),mul(b(i,o),b(j,l))))),
                          neg(summ(prod([b(idx[u],idx[v]),*(a[idx[w]]for w in range(4)if w!=u and w!=v)])
                                   for u,v in itertools.combinations(range(4),2))))
                    y=cprod(z[r],poly)
                    accum=[add(a,b)for a,b in zip(accum,y)]
                for part in range(2):
                    row=pi+15*part
                    m,r=accum[part]
                    val=abs(m-F(Rnum[row][c],Q))+r
                    # Common dyadic overestimate; simplifies exact kernel sums.
                    n=val*2**50
                    bound=F((n.numerator+n.denominator-1)//n.denominator,2**50)
                    err[row][c]=bound
        raw_mass=sum(x*x for row in err for x in row)
        raw_e=ceil_sqrt_rational(raw_mass)
        raw_norm=ceil_sqrt_rational(F(sum(x*x for row in Rnum for x in row),Q*Q))
        # Parse already kernel-proven rounded Gram numerator, preserving index.
        text=(gram_dir/(key.upper()+".lean")).read_text().split("def numeratorRows")[1].split(":=")[1].split("def factorRows")[0]
        vals=list(map(int,re.findall(r"-?\d+",text)))
        assert len(vals)==21*nn,(key,len(vals))
        Pnum=[vals[i*nn:(i+1)*nn]for i in range(21)]
        perr=[]
        for i,w in enumerate(Wnum):
            perr.append([abs(sum(a*b for a,b in zip(w,col))-Pnum[i][j]*2**60)for j,col in enumerate(zip(*Rnum))])
        proj_mass=F(sum(x*x for row in perr for x in row),Q**4)
        proj_e=ceil_sqrt_rational(proj_mass)
        total=proj_e+WNORM*raw_e+ERR_W*raw_norm
        result[key]={"width":nn,"raw_num":Rnum,
            "raw_error_num":[[int(x*2**50)for x in row]for row in err],
            "raw_error_scale":2**50,"raw_error_sq":str(raw_mass),"raw_error_bound":str(raw_e),
            "raw_reference_norm":str(raw_norm),"projection_error_sq":str(proj_mass),
            "projection_error_bound":str(proj_e),"physical_projected_error_bound":str(total),
            "physical_projected_error_approx":float(total)}
        print(key,"raw err",float(raw_e),"raw norm",float(raw_norm),"proj err",float(proj_e),"total",float(total),flush=True)
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("packet",type=Path)
    ap.add_argument("predictor",type=Path)
    ap.add_argument("gram_dir",type=Path)
    ap.add_argument("frame_source",type=Path)
    ap.add_argument("out",type=Path)
    x=ap.parse_args()
    p=load(x.packet);q=load(x.predictor)
    assert p["seed"]==q["seed"]==3 and q["parent_sha256"]==sha(x.packet)
    result=derive(p,q,x.gram_dir,x.frame_source)
    out={"scope":"exact finite rational proposal using desired actual physical H/U/H2/W comparison boxes; U and H2 source binding pending",
         "packet_sha256":sha(x.packet),"predictor_packet_sha256":sha(x.predictor),"frame_source_sha256":sha(x.frame_source),
         "budgets":{"H":str(ERR_H),"U":str(ERR_U),"H2":str(ERR_H2),"W":str(ERR_W),"Wnorm":str(WNORM)},"matrices":result}
    x.out.write_bytes(gzip.compress(json.dumps(out,separators=(",",":")).encode(),mtime=0))
    print("packet",sha(x.out),flush=True)

if __name__=="__main__":
    main()
