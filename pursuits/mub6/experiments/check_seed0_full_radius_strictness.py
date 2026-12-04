"""Prove R(theta0+M*w)>259 on the original seed-zero ball by exact Fourier/Taylor bounds."""
import argparse
from collections import Counter
from fractions import Fraction as Q
import hashlib
import itertools
import json
from math import ceil, factorial, isqrt, prod
from pathlib import Path

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from check_atlas_center_samples import trig_point
from cover_seed_atlas_spheres import load_cert

ZERO = (0,0,0,0)
SCALE = 2**80


class Laurent(dict):
    """Integer Laurent polynomials in the four unit seed phases."""
    def __add__(a,b):
        out=Counter(a)
        out.update(b if isinstance(b,Laurent) else {ZERO:b})
        return Laurent((k,c) for k,c in out.items() if c)
    __radd__=__add__

    def __neg__(a):
        return Laurent((k,-c) for k,c in a.items())

    def __sub__(a,b):
        return a+(-b)

    def __rsub__(a,b):
        return -a+b

    def __mul__(a,b):
        if not isinstance(b,Laurent):
            return Laurent((v,c*b) for v,c in a.items() if c*b)
        out=Counter()
        for x,c in a.items():
            for y,d in b.items():
                out[tuple(i+j for i,j in zip(x,y))]+=c*d
        return Laurent((k,c) for k,c in out.items() if c)
    __rmul__=__mul__

    def adj(a):
        # On the unit torus conjugation sends each frequency to its negative.
        return Laurent((tuple(-j for j in k),c) for k,c in a.items())


def source_polynomial():
    p=[Laurent({tuple(int(i==j) for i in range(4)):1}) for j in range(4)]
    s=-(1+p[0]+p[1])
    t=-(1+p[2]+p[3])
    b=-(1+p[2]*p[0].adj()+p[3]*p[1].adj())
    x,y,z=[a*a.adj() for a in (s,t,b)]
    P=x+y+z
    j=s*b*t.adj()
    j=j+j.adj()
    g=27-3*P+j
    eta=9-P+j
    chi=x*y+x*z+y*z-x*y*z-(P-9)*(P-18)+(P-15)*j
    result=4*g*g*eta-chi*chi
    if result.adj()!=result:
        raise ValueError("source expansion is not real on the unit torus")
    return result


def ceil_div(n,d):
    return -((-n)//d)


class Fixed:
    """Scaled integer center and scaled absolute error."""
    def __init__(self,c,r):
        self.c,self.r=c,r

    def __add__(a,b):
        return Fixed(a.c+b.c,a.r+b.r)

    def __neg__(a):
        return Fixed(-a.c,a.r)

    def __sub__(a,b):
        return a+(-b)

    def __mul__(a,b):
        # Floor rounding of the center contributes at most one unit.
        radius=ceil_div(abs(a.c)*b.r+abs(b.c)*a.r+a.r*b.r,SCALE)+1
        return Fixed((a.c*b.c)//SCALE,radius)


def cmul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])


def arg_box(theta):
    # trig_point checks the rational hypotheses of the kernel-verified 128-step bound.
    c,s=trig_point(theta)
    assert Q(1,2**241)<Q(1,SCALE)
    return tuple(Fixed((x*SCALE).__floor__(),2) for x in (c,s))


def character(indices, phases):
    z=(Fixed(SCALE,0),Fixed(0,0))
    for n,p in zip(indices,phases):
        b=p if n>=0 else (p[0],-p[1])
        for _ in range(abs(n)):
            z=cmul(z,b)
    return z


def upper_sqrt(q):
    den=2**32
    a=q*den**2
    top=isqrt(a.numerator//a.denominator)+1
    upper=Q(top,den)
    assert q<=upper**2
    return upper


def source(x):
    return Q.from_float(float.fromhex(x))


def audit():
    row=load_cert(ATLAS)["seeds"][0]
    r=source(row['r'])
    theta=list(map(source,row['theta0']))
    frame=list(map(source,row['Mth']))
    md=max(x.denominator for x in frame)
    m=[int(x*md) for x in frame]
    assert all(Q(x,md)==a for x,a in zip(m,frame))
    phases=list(map(arg_box,theta))
    coefficients=source_polynomial()
    rows=[]
    tail=Q()
    peak=Q()
    for nu,c in sorted(coefficients.items()):
        z=character(nu,phases)
        # A = nu^T M, integer numerator with shared exact frame denominator md.
        a=[sum(nu[i]*m[4*i+j] for i in range(4)) for j in range(4)]
        shift=r*upper_sqrt(Q(sum(t*t for t in a),md**2))
        peak=max(peak,shift)
        tail+=abs(c)*shift**5/factorial(5)
        rows.append((c,z,a))
    result=[]
    for k in range(5):
        frob=0
        for idx in itertools.combinations_with_replacement(range(4),k):
            center=rad=0
            for c,z,a in rows:
                comp=(z[0],-z[1],-z[0],z[1])[k%4]
                p=c*prod(a[j] for j in idx)
                center+=p*comp.c
                rad+=abs(p)*comp.r
            if k==0:
                r0=Q(center-rad,SCALE)
            mult=factorial(k)//prod(factorial(n) for n in Counter(idx).values())
            frob+=mult*(abs(center)+rad)**2
        if k:
            # The squared Frobenius bound applies to ordered tensor indices.
            sq=Q(frob*r.numerator**(2*k), (SCALE*md**k*factorial(k)*r.denominator**k)**2)
            bound=ceil(upper_sqrt(sq))
            assert sq<=bound**2
            result.append(bound)
    if not (r0>302 and result==[20,5,1,1] and tail<16):
        raise ValueError("required global lower bound did not close")
    canon=json.dumps([[list(nu),c] for nu,c in sorted(coefficients.items())],separators=(",",":")).encode()
    return {"source_atlas_sha256":EXPECTED_SHA256,"seed_index":0,"original_radius_binary64":row["r"],
            "source_polynomial":"Step2.Statements.seedR","laurent_terms":len(coefficients),
            "laurent_l1":sum(map(abs,coefficients.values())),"coefficient_sha256":hashlib.sha256(canon).hexdigest(),
            "center_lower_strict":302,"scaled_tensor_frobenius_upper":result,
            "uniform_fifth_order_tail_upper_strict":16,"lower_bound_strict":259,
            "center_lower_exact":[r0.numerator,r0.denominator],
            "max_phase_shift_upper":[peak.numerator,peak.denominator],
            "tail_upper_exact":[tail.numerator,tail.denominator]}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    report=audit()
    if a.output:
        a.output.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print("original seed 0 R > ",report["lower_bound_strict"],"on the full source ball")
