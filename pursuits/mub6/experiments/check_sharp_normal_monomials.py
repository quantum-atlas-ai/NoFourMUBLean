"""Verify rational upper bounds for the original 90 sharp-normal monomials.

All arithmetic uses exact Fraction intervals. It verifies a bound on matrices
enclosed by the captured numerical boxes; binding those boxes to the true
Lean center/tangent/normal/Hessian remains a separate proof.
"""
import argparse
import gzip
import itertools
import json
from fractions import Fraction as F
from pathlib import Path

from check_sharp_normal_tensors import interval, add, neg, mul, cproduct

ZERO=(F(0),F(0))
SCALE=2**30

def total(xs):
    ans=ZERO
    for x in xs:
        ans=add(ans,x)
    return ans

def square(x):
    lo,hi=x
    return (0 if lo<=0<=hi else min(lo*lo,hi*hi),max(lo*lo,hi*hi))

def inv(x):
    assert x[0]>0
    return 1/x[1],1/x[0]

def point(x):
    return F(x),F(x)

def sub(a,b):
    return add(a,neg(b))

def abs_upper(x):
    return max(abs(x[0]),abs(x[1]))

def proposed_upper(x):
    hi=interval(x)[1]
    y=hi*SCALE
    return F((y.numerator+y.denominator-1)//y.denominator+2,SCALE)

def gram_positive(matrix, bound):
    """Interval LDL with positive pivots, proves bound² I minus AAᵀ positive."""
    n=len(matrix)
    B=[[sub(point(bound*bound*(i==j)),
           total(mul(a,b)for a,b in zip(matrix[i],matrix[j])))for j in range(n)]for i in range(n)]
    L=[[ZERO for _ in range(n)]for _ in range(n)]
    D=[]
    for j in range(n):
        p=sub(B[j][j],total(mul(square(L[j][k]),D[k])for k in range(j)))
        assert p[0]>0,(j,p[0])
        D.append(p)
        for i in range(j+1,n):
            t=sub(B[i][j],total(mul(mul(L[i][k],L[j][k]),D[k])for k in range(j)))
            L[i][j]=mul(t,inv(p))
    return min(x[0]for x in D)

def vector_square_upper(v):
    return total(square(x)for x in v)[1]

def check(p):
    source=p["source_matrices"]
    W=[[interval(e)for e in r]for r in source["W"]]
    z=[tuple(interval(e)for e in a)for a in source["center_products"]]
    diffs={}
    for k in ("U","H2","X"):
        A=[[interval(e)for e in r]for r in source[k]]
        diffs[k]=[[sub(a,b)for a,b in zip(A[6*i+c],A[6*j+c])]
                  for i,j in itertools.combinations(range(6),2)for c in range(6)]
    s,t,dx=(diffs[k]for k in ("U","H2","X"))
    ra=interval(p["scalar"]["ra"])[1]
    result=[]
    for row,term in enumerate(p["L3a_terms"]):
        assert term["row"]==row
        amp,vel,curv,normal=[proposed_upper(term[k])for k in ("amplitude","velocity","curvature","normal")]
        components=[cproduct((W[i][row//6],neg(W[i][15+row//6])),z[row])for i in range(21)]
        re,im=map(list,zip(*components))
        a,c=vector_square_upper(re),vector_square_upper(im)
        b=abs_upper(total(mul(u,v)for u,v in zip(re,im)))
        assert amp*amp>=a and amp*amp>=c and (amp*amp-a)*(amp*amp-c)>=b*b,(row,"amplitude")
        assert vel*vel>=vector_square_upper(s[row]),(row,"velocity")
        assert normal*normal>=vector_square_upper(dx[row]),(row,"normal")
        curvature=[t[row][4*i:4*i+4]for i in range(4)]
        pivot=gram_positive(curvature,curv)
        speed=vel+ra*curv
        upper=amp*normal*(speed**3+3*curv*speed)
        fifth=amp*(speed**5+10*curv*speed**3+15*curv**2*speed)
        result.append({"row":row,"amp":str(amp),"velocity":str(vel),"curv":str(curv),"normal":str(normal),
                       "speed":str(speed),"term":str(upper),"fifth_term":str(fifth),
                       "min_ldl_pivot_approx":float(pivot)})
    bound=sum(F(r["term"])for r in result)
    fifth_bound=sum(F(r["fifth_term"])for r in result)
    assert bound<F("47.16")
    assert fifth_bound<F("107.618")
    return {"scope":"independent exact rational interval amplitude, velocity, curvature and normal checks in captured boxes; not physical Lean binding",
            "seed":p["seed"],"L3a_bound":str(F("47.16")),"sum":str(bound),"sum_approx":float(bound),
            "L5_bound":str(F("107.618")),"L5_sum":str(fifth_bound),"L5_sum_approx":float(fifth_bound),"terms":result}

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet",type=Path)
    parser.add_argument("out",type=Path)
    args=parser.parse_args()
    with gzip.open(args.packet,"rt")as f:
        out=check(json.load(f))
    args.out.write_text(json.dumps(out,indent=2)+"\n")
    print("90 exact interval monomial bounds L3a",out["sum_approx"],"L5",out["L5_sum_approx"])
