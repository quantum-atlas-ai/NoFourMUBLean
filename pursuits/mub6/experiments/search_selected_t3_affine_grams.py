"""Search universal affine replacements for selected T3 caps surviving point screen.

Floating operations only propose S-procedure multipliers. A replacement is
recorded only when the pinned original geometry passes exact LDL checks at
both rational pi endpoints (or the single zero-winding case).
"""
import argparse
import hashlib
import json
from pathlib import Path
from fractions import Fraction as Q
import math
import numpy as np

from atlas_affine_transfers import (PI_RANGE,read_seed,inverse,matmul,leading_corner_map,
    leading_orientation,check_one,lean_module)
from check_seed_atlas_cap_rows import ATLAS,EXPECTED_SHA256
from cover_seed_atlas_spheres import load_cert
from screen_selected_t3_affine_replacements import affine_target


def propose(mapping, normal, height):
    A,b,p=mapping
    A=np.array(A,dtype=float)
    b=np.array(b,dtype=float)+float(sum(PI_RANGE)/2)*np.array(p,dtype=float)
    v=np.array(normal,dtype=float)
    vn=float(np.linalg.norm(v))
    v/=vn;h=float(height)/vn
    G=A.T@A;g=A.T@b;bb=float(b@b)
    eig=float(np.linalg.eigvalsh(G)[-1])
    scale=max(1.,eig)
    def eval_at(t):
        lam=eig+scale*math.exp(t)
        try:
            H=lam*np.eye(4)-G
            Mv=np.linalg.solve(H,v);Mg=np.linalg.solve(H,g)
            mu=max(0.,2*(h-float(v@Mg))/float(v@Mv))
            q=g+mu*v/2
            val=lam-mu*h+bb+float(q@np.linalg.solve(H,q))
            return val,lam,mu
        except (ValueError,ArithmeticError,np.linalg.LinAlgError):
            return float("inf"),lam,0.
    grid=np.linspace(-30,8,153)
    values=[eval_at(float(t)) for t in grid]
    m=min(range(len(values)),key=lambda i:values[i][0])
    lo=float(grid[max(0,m-1)]);hi=float(grid[min(len(grid)-1,m+1)])
    # Deterministic 1D refinement; exact check below, not a proof by optimization.
    for _ in range(50):
        x=(2*lo+hi)/3;y=(lo+2*hi)/3
        if eval_at(x)[0]<eval_at(y)[0]:hi=y
        else:lo=x
    return min([values[m],eval_at((lo+hi)/2)],key=lambda t:t[0])


def search(atlas,screen,out):
    source=[read_seed(r) for r in atlas["seeds"]];invs={};attempts=[];accepted=[]
    out.mkdir(parents=True,exist_ok=True)
    for r in screen["rows"]:
        i,j=r["seed"],r["cap"];seed=atlas["seeds"][i];cap=seed["caps"]["caps"][j]
        for cand in r["candidates"]:
            g=cand["group_index"];tr=seed["transfers"][g];dst=tr["target"];src=source[i]
            if tr["kind"]=="T1":
                C=leading_corner_map(tr);c,m,rr,o=src
                src=([x[0] for x in matmul(C,[[v] for v in c])],matmul(C,m),rr,leading_orientation(o,tr["g"]))
            if dst not in invs:invs[dst]=inverse(source[dst][1])
            mapping=affine_target(src,source[dst],invs[dst],tr["wind"])
            if mapping is None:raise ValueError("screened orientation has changed")
            bound,lam,mu=propose(mapping,cap["v"],Q.from_float(float.fromhex(cap["h"])))
            a={"seed":i,"cap":j,"group_index":g,"target":dst,"kind":tr["kind"],
               "floating_proposal_bound":bound if math.isfinite(bound) else None}
            if not math.isfinite(bound) or bound>=1:
                a["status"]="no-float-proposal";attempts.append(a);continue
            proposal={"v":cap["v"],"h":cap["h"],"group_index":g,
                      "lambda_":float(lam).hex(),"mu":float(mu).hex(),"s":float(max(0.,bound)).hex()}
            try:
                results=[check_one(src,source[dst],invs[dst],tr["wind"],proposal,pi)
                         for pi in PI_RANGE if any(tr["wind"])] if any(tr["wind"]) else [
                             check_one(src,source[dst],invs[dst],tr["wind"],proposal,Q(0))]
            except ValueError as err:
                a.update(status="exact-rejected",reason=str(err));attempts.append(a);continue
            a.update(status="exact-gram",proposal=proposal,winding=tr["wind"],
                     min_pivots=[str(min(x[2])) for x in results],bound=str(results[0][-1]))
            # Regenerate the existing kernel witness generator using the same
            # original cap normal/height and explicit alternate transfer group.
            old=seed["caps"]["caps"][j]
            seed["caps"]["caps"][j]=proposal
            try:text=lean_module(atlas,i,j,linear_t1=tr["kind"]=="T1")
            finally:seed["caps"]["caps"][j]=old
            f=out/f"Seed{i:04}Cap{j:03}Group{g:03}.lean";f.write_text(text)
            a["candidate_source"]=f.name;a["source_sha256"]=hashlib.sha256(f.read_bytes()).hexdigest()
            attempts.append(a);accepted.append(a)
    return {"scope":"Numerical multiplier search plus exact Gram witness check; real Lean transfer binding pending",
            "atlas_sha256":EXPECTED_SHA256,"attempts":attempts,"accepted":accepted}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("screen",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--atlas",type=Path,default=ATLAS)
    a=p.parse_args()
    data=json.loads(a.screen.read_text())
    if data["atlas_sha256"]!=EXPECTED_SHA256 or data["caps"]!=161:raise ValueError("screen scope differs")
    r=search(load_cert(a.atlas),data,a.output)
    (a.output/"result.json").write_text(json.dumps(r,indent=2)+"\n")
    from collections import Counter
    print(Counter(x["status"] for x in r["attempts"]))
    print("exact candidate caps",len({(x["seed"],x["cap"]) for x in r["accepted"]}))


if __name__=="__main__":main()
