"""Exact candidate for compact rounded Gram certificates of original T0 caps.

A rounded factor is only a proposal. Check the full rational defect matrix
and strict margin s+10*delta<1 for the homogeneous norm squared equal to 2.
The generic real transport theorem and Lean checks are separate obligations.
"""
import argparse
from fractions import Fraction as F
import hashlib
import json
from math import isqrt
from pathlib import Path

from atlas_affine_transfers import check_one, inverse, read_atlas, read_seed, read_dyadic, ARCHIVE_SHA
from export_atlas_transfer_shard import keys, geometry_digest


def round_root(x, scale):
    """Nearest integer to sqrt(x)*scale, determined by exact squared comparison."""
    if x<0:raise ValueError("negative square")
    q=x*scale*scale
    i=isqrt(q.numerator//q.denominator)
    if q >= (F(i)+F(1,2))**2:i+=1
    return i


def rounded(result,normal,bits=16):
    k,rows,p,m,lam,s=result
    for b in range(bits,65,4):
        scale=2**b
        fact=[[(-1 if x<0 else 1)*round_root(p[i]*x*x,scale) for x in row]
              for i,row in enumerate(rows)]
        defect=[]
        for i in range(5):
            row=[]
            for j in range(5):
                left=sum(k[r][i]*k[r][j] for r in range(4))
                left+=F(sum(fact[r][i]*fact[r][j] for r in range(5)),scale*scale)
                left+=m*F(normal[i]*(j==4)+(i==4)*normal[j],2)
                right=lam*(i==j)+(s-2*lam)*(i==j==4)
                row.append(abs(left-right))
            defect.append(row)
        delta=max(map(max,defect))
        grid=F(-(-delta.numerator*scale//delta.denominator),scale)
        if s+10*grid <1:
            return {"scale":scale,"factor":fact,"delta":grid,"max_defect":delta,
                    "norm_bound":s,"margin":1-s-10*grid,
                    "cap_multiplier":m,"sphere_multiplier":lam,"target_map":k}
    raise ValueError("rounded defect did not fit original margin")


def encode(v):
    if isinstance(v,F):return str(v)
    raise TypeError(type(v))


def run(raw,start,stop):
    items=keys(raw,start,stop);out=[];inv={};seeds={}
    for key in items:
        src,pos,group,dst,wind=key
        if any(wind):continue
        for i in (src,dst):
            if i not in seeds:seeds[i]=read_seed(raw["seeds"][i])
        if dst not in inv:inv[dst]=inverse(seeds[dst][1])
        cap=raw["seeds"][src]["caps"]["caps"][pos]
        exact=check_one(seeds[src],seeds[dst],inv[dst],wind,cap,F(0))
        normal=[*cap["v"],-read_dyadic(cap["h"])]
        witness=rounded(exact,normal)
        out.append({"entry":key,"geometry_sha256":geometry_digest(raw,key),**witness})
    return {"scope":"candidate rational entry defects checked; not Lean",
            "atlas_sha256":ARCHIVE_SHA,"source_range":[start,stop],"checks":out,
            "nonzero_windings_excluded":[x for x in items if any(x[4])]}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--start",type=int,required=True);p.add_argument("--stop",type=int,required=True)
    a=p.parse_args();raw=read_atlas(a.certificate)
    if not 0<=a.start<a.stop<=len(raw["seeds"]):p.error("invalid source range")
    result=run(raw,a.start,a.stop)
    a.output.write_text(json.dumps(result,default=encode,indent=2)+"\n")
    print("verified rational candidate caps",len(result["checks"]),"max scale",max((v["scale"] for v in result["checks"]),default=0))
