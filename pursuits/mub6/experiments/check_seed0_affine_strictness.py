"""Recompute the 256 exact rational local lower bounds consumed by the affine strict-seed proof."""
from dataclasses import dataclass
from fractions import Fraction as Q
import itertools
import json
from pathlib import Path
import argparse

from check_atlas_center_samples import trig_point
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert

DIM = 4
COARSE = 2**40


@dataclass(frozen=True)
class Affine:
    center: Q
    linear: tuple[Q, ...]
    error: Q

    @staticmethod
    def constant(n):
        return Affine(Q(n), (Q(0),)*DIM, Q(0))

    def __add__(self, other):
        if not isinstance(other,Affine):
            other=Affine.constant(other)
        return Affine(self.center+other.center,tuple(x+y for x,y in zip(self.linear,other.linear)),self.error+other.error)

    __radd__=__add__

    def __neg__(self):
        return Affine(-self.center,tuple(-x for x in self.linear),self.error)

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other,Affine):
            other=Affine.constant(other)
        lin=tuple(self.center*y+other.center*x for x,y in zip(self.linear,other.linear))
        tail=(sum(map(abs,self.linear))+self.error)*(sum(map(abs,other.linear))+other.error)
        err=abs(self.center)*other.error+abs(other.center)*self.error+tail
        return Affine(self.center*other.center,lin,err)

    __rmul__=__mul__

    def lower(self):
        return self.center-sum(map(abs,self.linear))-self.error


@dataclass(frozen=True)
class Pair:
    re: Affine
    im: Affine

    def __add__(self, other):
        if not isinstance(other,Pair):
            return Pair(self.re+other,self.im)
        return Pair(self.re+other.re,self.im+other.im)

    __radd__=__add__

    def __neg__(self):
        return Pair(-self.re,-self.im)

    def __mul__(self, other):
        return Pair(self.re*other.re-self.im*other.im,self.re*other.im+self.im*other.re)

    def conjugate(self):
        return Pair(self.re,-self.im)

    def norm_sq(self):
        return self.re*self.re+self.im*self.im


def polynomial(p):
    s=-(1+p[0]+p[1])
    t=-(1+p[2]+p[3])
    rho=-(1+p[2]*p[0].conjugate()+p[3]*p[1].conjugate())
    x,y,z=[v.norm_sq() for v in (s,t,rho)]
    total=x+y+z
    j=2*(s*rho*t.conjugate()).re
    g=27-3*total+j
    eta=9-total+j
    chi=x*y+x*z+y*z-x*y*z-(total-9)*(total-18)+(total-15)*j
    return 4*g*g*eta-chi*chi


def phase_forms(base, slopes, cell):
    h=sum(a*(2*j-3) for j,a in zip(cell,slopes))
    shift_radius=sum(map(abs,slopes))
    if abs(h)>1 or shift_radius>1:
        raise ValueError("the analytic small-angle hypothesis fails")
    c,s=base
    cos_poly=1-h*h/2
    sin_poly=h-h**3/6
    cos_mid=c*cos_poly-s*sin_poly
    sin_mid=s*cos_poly+c*sin_poly
    mid_error=Q(4,COARSE)+2*(abs(h)**4*Q(5,96)+abs(h)**5/100)
    error=mid_error*(1+shift_radius)+shift_radius**2
    return Pair(Affine(cos_mid,tuple(-sin_mid*x for x in slopes),error),
                Affine(sin_mid,tuple(cos_mid*x for x in slopes),error))


def audit(seed=0, lower=19):
    """Use the exact released seed data; the historical default remains Seed 0 and 19."""
    row=load_cert(ATLAS)["seeds"][seed]
    radius=Q.from_float(float.fromhex(row["r"]))
    theta=[Q.from_float(float.fromhex(x)) for x in row["theta0"]]
    frame=[Q.from_float(float.fromhex(x)) for x in row["Mth"]]
    coarse=[tuple(Q((v*COARSE).__floor__(),COARSE) for v in trig_point(x)) for x in theta]
    slopes=[tuple(radius*frame[4*i+j]/4 for j in range(DIM)) for i in range(DIM)]
    answers=[]
    for cell in itertools.product(range(4),repeat=DIM):
        phases=[phase_forms(coarse[i],slopes[i],cell) for i in range(DIM)]
        bound=polynomial(phases).lower()
        if bound<=lower:
            raise ValueError(f"source cell {cell} fails the strict lower bound")
        answers.append((bound*2**32).__floor__())
    return {"source_atlas_sha256":EXPECTED_SHA256,"source_index":seed,"cells":len(answers),
            "coarse_phases":[[int(x*COARSE) for x in value] for value in coarse],
            "coarse_denominator":COARSE,"lower_denominator":2**32,"lower_numerators":answers}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    p.add_argument("--seed",type=int,choices=range(2775),default=0,metavar="0..2774")
    p.add_argument("--lower",type=Q,default=Q(19))
    args=p.parse_args()
    report=audit(args.seed,args.lower)
    if args.output:args.output.write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
    print(f"Seed {args.seed}: 256 original cube cells with strict R>{args.lower}, minimum dyadic lower numerator",min(report["lower_numerators"]))
