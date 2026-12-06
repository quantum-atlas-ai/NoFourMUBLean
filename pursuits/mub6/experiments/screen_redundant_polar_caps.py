"""Screen original caps that can be removed while retaining sphere coverage.

For positive heights h, the dual hull H = conv(v/h) contains the closed unit
ball in its interior iff each supporting facet has distance > 1 from 0.
A Qhull result is only a floating-point proposal, never a Lean proof.  Positive
candidates still need fresh exact polar vertices/ridges and a source binding.
"""
import argparse, hashlib, json, math
from pathlib import Path
from atlas_affine_transfers import read_atlas
from check_seed_atlas_polar_neighbors import certify, slack
from cover_seed_atlas_spheres import read_caps
import numpy as np
from scipy.spatial import ConvexHull, QhullError


def screen_one(seed, tolerance):
    caps=seed["caps"]["caps"]
    if len(caps)<6:
        return {"caps":len(caps),"center_uncovered":[],"candidates":[],"original_min_support":None}
    v=np.array([c['v']for c in caps],dtype=np.float64)
    h=np.array([float.fromhex(c['h'])for c in caps])
    if np.any(h<=0):raise ValueError("nonpositive height")
    p=v/h[:,None];u=v/np.linalg.norm(v,axis=1)[:,None]
    # A center hit by no remaining cap gives an explicit approximate
    # obstruction to removing that cap. Only use it for screening.
    hits=u@p.T
    hits[np.arange(len(caps)),np.arange(len(caps))]=-np.inf
    possible=np.where(np.max(hits,axis=1)>=1-tolerance)[0]
    center_uncovered=np.where(np.max(hits,axis=1)<1-tolerance)[0]
    old=ConvexHull(p)
    support=-old.equations[:,-1]/np.linalg.norm(old.equations[:,:4],axis=1)
    original=float(support.min())
    if original<=1+tolerance:
        return {"caps":len(caps),"center_uncovered":center_uncovered.tolist(),"candidates":[],
                "original_min_support":original,"ambiguous_original":True}
    good=[]
    # Dropping a cap can only shrink the dual hull. A strictly positive
    # candidate is independently recertified before any graph change.
    for i in possible:
        keep=[j for j in range(len(caps))if j!=i]
        try:
            hull=ConvexHull(p[keep])
        except QhullError:
            continue
        eq=hull.equations;s=-eq[:,-1]/np.linalg.norm(eq[:,:4],axis=1)
        mn=float(s.min())
        if mn>1+tolerance:
            simplices=sorted({tuple(sorted(keep[int(j)]for j in x))for x in hull.simplices})
            cap=caps[int(i)];tr=seed['transfers'][cap['group_index']]
            good.append({"cap":int(i),"group":cap['group_index'],"kind":tr['kind'],"target":tr['target'],
                         "min_support":mn,"simplices":simplices})
    return {"caps":len(caps),"center_uncovered":center_uncovered.tolist(),"candidates":good,
            "original_min_support":original,"tested_removals":len(possible)}


def exact_reduction(seed, candidate):
    """Fresh exact certificate for ONE removed original cap, no hidden reindexing."""
    original = seed["caps"]["caps"]
    drop = candidate["cap"]
    keep = [i for i in range(len(original)) if i != drop]
    lookup = {j: i for i, j in enumerate(keep)}
    cells = [list(map(lookup.__getitem__, c)) for c in candidate["simplices"]]
    # The cap list is the exact original binary64 data, only subset/reindex.
    record = dict(seed, caps={"caps": [original[j] for j in keep],
        "coverage": dict(seed["caps"]["coverage"], cap_count=len(keep), simplices=cells)})
    proof = certify(record, export=True)
    if proof["unit_norm_vertices"] != 0:
        raise ValueError("candidate not strictly inside unit ball")
    rows = [tuple(v*c.denominator for v in c.normal) + (-c.numerator,) for c in read_caps(record)]
    # Stronger independent test than the minimal local-neighbor certificate:
    # all exact new rational vertices satisfy every retained original plane.
    if any(slack(row, v) < 0 for v in proof["integer_vertices"] for row in rows):
        raise ValueError("candidate facet not supporting for exact original caps")
    proof["retained_original_indices"] = keep
    proof["removed_original_index"] = drop
    proof["all_retained_planes_checked"] = len(rows)*len(proof["integer_vertices"])
    return proof


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("atlas",type=Path);p.add_argument("out",type=Path)
    p.add_argument("--start",type=int,default=0);p.add_argument("--stop",type=int,required=True)
    p.add_argument("--tolerance",type=float,default=1e-8)
    p.add_argument("--exact",action="store_true",help="independently certify positive single removals with original exact polar neighbor theorem inputs")
    a=p.parse_args();raw=read_atlas(a.atlas);assert 0<=a.start<a.stop<=len(raw['seeds'])
    rows=[]
    for i in range(a.start,a.stop):
        r=screen_one(raw["seeds"][i],a.tolerance)
        if a.exact:
            for c in r["candidates"]:
                try:
                    c["exact"]=exact_reduction(raw["seeds"][i],c)
                except (ValueError, KeyError) as exc:
                    c["exact_failure"]=str(exc)
        rows.append({"seed":i,**r})
        if r['candidates']:print(i,len(r['candidates']),flush=True)
    result={"scope":"numerical proposals and optional independent exact polar inputs; no new Lean coverage or graph deletion",
            "range":[a.start,a.stop],"atlas_sha256":hashlib.sha256(a.atlas.read_bytes()).hexdigest(),
            "tolerance":a.tolerance,"tested_seeds":len(rows),
            "total_caps":sum(r['caps']for r in rows),"test_removals":sum(r.get('tested_removals',0)for r in rows),
            "positive":sum(len(r['candidates'])for r in rows),
            "exact_positive":sum("exact" in c for r in rows for c in r["candidates"]),"rows":rows}
    a.out.write_text(json.dumps(result,indent=2)+"\n")
    print({k:v for k,v in result.items()if k!='rows'})
if __name__=='__main__':main()
