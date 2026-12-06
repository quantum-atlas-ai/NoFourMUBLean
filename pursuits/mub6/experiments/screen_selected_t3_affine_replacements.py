"""Screen alternative published T0/linear-T1 targets at exact T3 cap witnesses.

A certified lower bound >= 1 excludes that *specific* affine target as a
replacement for the whole cap (strict interior required). Surviving proposals
still need a universal positive Gram certificate and Lean physical transfer.
No claims are made for nonlinear T1 targets or new unlisted targets.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
import gzip
import hashlib
import json
from math import isqrt
from pathlib import Path

from atlas_affine_transfers import (PI_RANGE, read_seed, inverse, matmul,
    leading_corner_map, leading_orientation)
from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert


def add(x,y):return x[0]+y[0],x[1]+y[1]
def mul(c,x):return min(c*x[0],c*x[1]),max(c*x[0],c*x[1])

def unit_intervals(v,bits=96):
    n=sum(x*x for x in v)
    d=1<<bits
    t=isqrt(n*d*d)
    lo,hi=Q(t,d),Q(t+1,d)
    if t*t==n*d*d:hi=lo
    if not lo>0:raise ValueError("zero direction")
    return [(min(Q(x)/lo,Q(x)/hi),max(Q(x)/lo,Q(x)/hi)) for x in v]


def affine_target(source,target,target_inv,wind):
    cs,ms,rs,os=source;ct,_,rt,ot=target
    if os!=ot or rs<=0 or rt<=0:return None
    a=matmul(target_inv,[[rs*x/rt for x in row] for row in ms])
    b=[row[0] for row in matmul(target_inv,[[(x-y)/rt] for x,y in zip(cs,ct)])]
    p=[row[0] for row in matmul(target_inv,[[Q(2*w)/rt] for w in wind])]
    return a,b,p


def lower_norm_sq(mapping,xs):
    a,b,p=mapping
    ans=Q(0)
    for row,c,k in zip(a,b,p):
        interval=add((c,c),mul(k,PI_RANGE))
        for d,x in zip(row,xs):interval=add(interval,mul(d,x))
        lo,hi=interval
        if lo>0:ans += lo*lo
        elif hi<0:ans += hi*hi
    return ans


def read_witnesses(path,receipt):
    raw=path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=receipt["witness_sha256"]:
        raise ValueError("unexpected outside witness archive")
    d=json.loads(gzip.decompress(raw))
    if d["atlas_sha256"]!=EXPECTED_SHA256 or len(d["witnesses"])!=161:
        raise ValueError("unexpected witness scope")
    return d["witnesses"]


def screen(atlas, witnesses, selected):
    sources=[read_seed(row) for row in atlas["seeds"]]
    inverses={}
    results=[]
    for item in witnesses:
        i,j,v=item["seed"],item["cap"],item["integer_vertex"]
        row=atlas["seeds"][i]
        cap=row["caps"]["caps"][j]
        if row["transfers"][cap["group_index"]]["kind"]!="T3":raise ValueError("unexpected cap kind")
        # The outside witness of the deletion is in this original T3 cap.
        direction=v[:4];n=sum(x*x for x in direction)
        dot=sum(x*y for x,y in zip(direction,cap["v"]))
        h=Q.from_float(float.fromhex(cap["h"]))
        if dot<0 or dot*dot<h*h*n:raise ValueError(f"outside witness not in T3 cap {i}:{j}")
        xs=unit_intervals(direction);counts=Counter();candidates=[]
        for g,tr in enumerate(row["transfers"]):
            typ=tr["kind"]
            if typ not in ("T0","T1"):continue
            dst=tr["target"]
            if dst not in selected:
                counts["target-not-selected"]+=1;continue
            source=sources[i]
            if typ=="T1":
                try:corner=leading_corner_map(tr)
                except ValueError:
                    counts["nonlinear-T1"]+=1;continue
                c,m,r,o=source
                source=([x[0] for x in matmul(corner,[[v] for v in c])],matmul(corner,m),r,
                        leading_orientation(o,tr["g"]))
            if dst not in inverses:inverses[dst]=inverse(sources[dst][1])
            mapping=affine_target(source,sources[dst],inverses[dst],tr["wind"])
            if mapping is None:
                counts["incompatible-"+typ]+=1;continue
            lower=lower_norm_sq(mapping,xs)
            if lower>=1:
                counts["exact-outside-"+typ]+=1
            else:
                counts["surviving-"+typ]+=1
                candidates.append({"group_index":g,"kind":typ,"target":dst,
                                   "point_norm_sq_lower":[lower.numerator,lower.denominator]})
        results.append({"seed":i,"cap":j,"counts":dict(counts),"candidates":candidates})
    return results


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("output",type=Path)
    p.add_argument("--atlas",type=Path,default=ATLAS)
    p.add_argument("--notes",type=Path,default=Path(__file__).resolve().parents[1]/"notes")
    a=p.parse_args()
    receipt=json.loads((a.notes/"atlas-selected-t3-no-drop-20261205.json").read_text())
    witnesses=read_witnesses(a.notes/receipt["witness_archive"],receipt)
    selected=set(map(int,json.loads((a.notes/"atlas-edge-closure-screen-20261205.json").read_text())["reachability_parent"]))
    data=screen(load_cert(a.atlas),witnesses,selected)
    all_counts=Counter()
    for r in data:all_counts.update(r["counts"])
    d={"scope":"Exact pointwise screen for existing T0 and leading-corner affine T1 targets only; survivors are not transfer proofs",
       "atlas_sha256":EXPECTED_SHA256,"witness_sha256":receipt["witness_sha256"],
       "caps":len(data),"counts":dict(all_counts),"rows":data}
    a.output.write_text(json.dumps(d,indent=2)+"\n")
    print(all_counts)
    print("Caps with survivors",sum(bool(r["candidates"]) for r in data))


if __name__=="__main__":main()
