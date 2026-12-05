"""Exact recentered quartic check on the original sphere and cap."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json

from check_cap001_quadratic_boxes import SCALE, LIMIT, interval, add, mul, square, data

RUN = Path(__file__).resolve().parent
ZERO = (0,0,0,0)
LINEAR = [tuple(int(i==j) for j in range(4)) for i in range(4)]
QUAD = [tuple(int(i==k)+int(j==k) for k in range(4)) for i in range(4) for j in range(i,4)]
MONOMIALS = [ZERO]+LINEAR+QUAD
LAMBDA = Q(309,256)
MU = Q(155,2**36)
CENTER = [Q(v,256) for v in [13,64,-244,40]]

def stack_sum(values):
    return (sum(v[0] for v in values), sum(v[1] for v in values))

def recenter(poly):
    result = defaultdict(list)
    for powers, coeff in poly.items():
        for exponents in product(*(range(p+1) for p in powers)):
            factor = Q(1)
            for i,p in enumerate(powers):
                factor *= comb(p, exponents[i])*CENTER[i]**(p-exponents[i])
            result[exponents].append(mul(coeff,interval(factor)))
    return {m:stack_sum(a) for m,a in result.items()}

def coefficients():
    origin, coeff, normal, height = data()
    aug = defaultdict(list)
    for c,r in zip(origin,coeff):
        expr = recenter(dict(zip(MONOMIALS, [c]+r)))
        for a,x in expr.items():
            for b,y in expr.items():
                aug[tuple(i+j for i,j in zip(a,b))].append(square(x) if a==b else mul(x,y))
    adjust = recenter({ZERO:interval(LAMBDA-MU*height), **{a:interval(MU*v) for a,v in zip(LINEAR,normal)},
                  **{m:interval(-LAMBDA) for m in QUAD if 2 in m}})
    for a,x in adjust.items():
        aug[a].append(x)
    polynomial = [(a,stack_sum(x)) for a,x in aug.items()]
    return polynomial, normal, height

def polynomial_pass(box, poly):
    axis = []
    for (lo,hi),center in zip(box,CENTER):
        mid = int(center*SCALE)
        shifted = lo-mid,hi-mid
        sq = square(shifted)
        axis.append([(SCALE,SCALE),shifted,sq,mul(shifted,sq),square(sq)])
    value = 0
    for powers,coeff in poly:
        term = coeff
        for i,p in enumerate(powers):
            if p:
                term = mul(term,axis[i][p])
        value += term[1]
    return value*SCALE <= LIMIT**2

def search():
    poly, normal, height = coefficients()
    hn, hd = height.numerator, height.denominator
    stack = [([(-SCALE,SCALE)]*4,0)]
    tree = bytearray()
    depths = [0,0,0]
    while stack:
        box,depth = stack.pop()
        squares = [square(a) for a in box]
        if sum(a[0] for a in squares) > SCALE or sum(a[1] for a in squares) < SCALE:
            reason = 0
        elif sum(v*box[i][v>=0] for i,v in enumerate(normal))*hd < hn*SCALE:
            reason = 1
        elif polynomial_pass(box,poly):
            reason = 2
        else:
            if depth >= 38:
                raise RuntimeError((depth,box,len(tree)))
            i = max(range(4), key=lambda j:box[j][1]-box[j][0])
            a,b = box[i]
            mid = (a+b)//2
            l,r = box.copy(),box.copy()
            l[i],r[i] = (a,mid),(mid,b)
            stack.extend([(r,depth+1),(l,depth+1)])
            tree.append(3+i)
            continue
        tree.append(reason)
        depths[reason] = max(depths[reason],depth)
    result = {'source':2346,'cap':1,'target':2711,'scale':SCALE,'norm_limit':str(Q(LIMIT,SCALE)),
              'lambda':str(LAMBDA),'mu':str(MU),'center':list(map(str,CENTER)), 'height':str(height),
              'normal':normal,'polynomial':poly,'leaf_counts':[tree.count(i) for i in range(3)],
              'max_depths':depths,'length':len(tree),'tree_sha256':sha256(tree).hexdigest()}
    (RUN/'group00-cap001-recentered-quartic-tree.bin').write_bytes(tree)
    (RUN/'group00-cap001-recentered-quartic-boxes.json').write_text(json.dumps(result,indent=2)+'\n')
    print({k:result[k] for k in ('leaf_counts','max_depths','length','tree_sha256')},flush=True)

if __name__=='__main__':
    search()
