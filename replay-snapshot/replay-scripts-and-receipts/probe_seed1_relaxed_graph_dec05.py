"""Evaluate how many physical edge checks the ranked cover actually needs."""
from fractions import Fraction
from hashlib import sha256
from collections import Counter
from pathlib import Path
import gzip
import json
from math import lcm
import sys
from time import monotonic

from continue_proofs_dec03 import t

repo = t.parent / "mub6-fourier-sc175-20261204"
sys.path.insert(0, str(repo/"pursuits/mub6/experiments"))
from export_seed1_stagec_coloring import source_graph
from export_sc175_color_cover import ranked_cover
from export_stagec_seed0_graph import bits
from replay_seed1_tangent_precision import source_parameters


def permitted(orth, cross):
    n = len(orth)
    universe = (1 << n) - 1
    ranks, domains, masks, choices = ranked_cover(orth,cross)
    forbidden = [0] * n
    for mask in masks:
        for v in bits(mask):
            forbidden[v] |= mask
    new_orth = [universe ^ row for row in forbidden]
    assert all(a & ~b == 0 for a,b in zip(orth,new_orth,strict=True))
    directional = []
    for v, rank in enumerate(ranks):
        cover = 0
        for k in choices[5*v:5*v+5]:
            cover |= masks[k]
        assert (cross[v] & domains[rank]) & ~cover == 0
        directional.append(cover | (universe ^ domains[rank]))
    new_cross = [0]*n
    for v,row in enumerate(directional):
        for w in bits(row):
            if directional[w] >> v & 1:
                new_cross[v] |= 1<<w
    assert all(a & ~b == 0 for a,b in zip(cross,new_cross,strict=True))
    return new_orth,new_cross,ranks,domains,masks,choices


def direct_counts(orth,cross,relaxed_o,relaxed_u):
    g,c,labs = source_parameters(t.parent/"mub6-intake-20261201/no-four",
                                 t/"seed1-relaxed-direct-qa",96)
    eu = c["EU"]
    par = c["par"]
    scale = g.KL.SDEN
    centers,radii,_ = zip(*labs,strict=True)
    radius_words = [int(r*scale) for r in radii]
    assert all(Fraction(k,scale)==r for r,k in zip(radii,radius_words,strict=True))
    qs = (2*par.pihi*g.KB.S6HI/scale, 6*par.epsU, g.KB.S6HI, g.KB.S6LO)
    d = lcm(*(x.denominator for x in qs))
    slope, zero, upper, lower = (int(x*d) for x in qs)
    squared_scale = d*d
    n = len(labs)
    avoided = Counter()
    original_joint = [[],[]]; relaxed_joint = [[],[]]
    for v in range(n):
        for w in range(v,n):
            zr,zi=eu[0]
            for a,b in zip(centers[v],centers[w],strict=True):
                x,y=eu[(a-b)%192];zr+=x;zi+=y
            value=(zr*zr+zi*zi)*squared_scale
            radius=zero+slope*(radius_words[v]+radius_words[w])
            z=par.Z
            direct_o = (radius*z)**2 < value
            direct_u = ((upper+radius)*z)**2 < value or (lower>radius and value<((lower-radius)*z)**2)
            for k,before,after,direct in ((0,orth[v],relaxed_o[v],direct_o),(1,cross[v],relaxed_u[v],direct_u)):
                kind="orth" if k==0 else "cross"
                if before >> w & 1:
                    continue
                avoided[(kind,"original_absent")] += 1
                if not direct:
                    original_joint[k].append([v,w])
                if after >> w & 1:
                    continue
                avoided[(kind,"relaxed_absent")] += 1
                if not direct:
                    relaxed_joint[k].append([v,w])
    report={k:{c:v for (key,c),v in avoided.items() if key==k} for k in ("orth","cross")}
    for key,a,b in zip(("orth","cross"),original_joint,relaxed_joint,strict=True):
        report[key].update({"original_joint":len(a),"relaxed_joint":len(b)})
    return report,relaxed_joint


def main():
    start=monotonic()
    orth,cross=source_graph()
    ro,ru,ranks,domains,masks,choices=permitted(orth,cross)
    report,required=direct_counts(orth,cross,ro,ru)
    graph={"seed":1,"orth":list(map(hex,ro)),"cross":list(map(hex,ru)),
           "ranks":ranks,"domains":list(map(hex,domains)),"masks":list(map(hex,masks)),
           "choices":choices,"required_joint":required,"counts":report}
    packed=gzip.compress(json.dumps(graph,separators=(",",":")).encode(),mtime=0)
    (t/"seed1-exact-relaxation-and-required-pairs.json.gz").write_bytes(packed)
    print(report,"seconds",round(monotonic()-start,2),"sha256",sha256(packed).hexdigest(),flush=True)

if __name__=="__main__":
    main()
