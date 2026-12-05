"""Find exact direct/joint physical witnesses required by the relaxed seed 1 rank proof."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from time import monotonic
import gzip
import json
import sys

import numpy as np

from continue_proofs_dec03 import t

repo=t.parent/"mub6-fourier-sc175-20261204"
sys.path.insert(0,str(repo/"pursuits/mub6/experiments"))
from replay_seed1_tangent_precision import read_atlas,source_parameters


candidate=t/"seed1-exact-relaxation-and-required-pairs.json.gz"
raw=candidate.read_bytes()
graph=json.loads(gzip.decompress(raw))
out=t/"seed1-relaxed-physical-pairs"
out.mkdir(exist_ok=True)
assert graph["seed"]==1 and len(graph["orth"])==len(graph["cross"])==783
assert [len(r) for r in graph["required_joint"]]==[13634,30808]
g,c,labs=source_parameters(t.parent/"mub6-intake-20261201/no-four",out/"geometry",96)
p,tan,tq,t2,rows,eu,ep=(c[k] for k in ("par","tc","tp","t2","W0","EU","EP"))
seed=read_atlas()[1]
original_phase=np.array([float.fromhex(x) for x in seed["P"]],dtype=float).reshape(6,6)/g.SC.TWO_PI
original_frame=np.array([float.fromhex(x) for x in seed["U"]],dtype=float).reshape(36,4)
phases=np.array([w for w,_,_ in labs],dtype=float)/192
radii=[s for _,s,_ in labs]
make_hint=g.KJ.LSMult(phases,radii,g.SC.cis_centre(original_phase),original_frame,tq.rHbar)
constants=g.KJ.consts(p,p.epsU,tq,tan)
ldata=[g.KJ.label_data(p,tan,rows,eu,ep,w) for w,_,_ in labs]
shared=Counter()
necessary=[[] for _ in labs]
for kind,chart in zip(("O","U"),graph["required_joint"],strict=True):
    for i,j in chart:
        assert i<j
        necessary[i].append((kind,j))

def test(kind,i,j,y0,y1,ye):
    a=g.KJ.per_label(p,t2,ldata[i],y0)
    b=g.KJ.per_label(p,t2,ldata[j],y1)
    q=g.KJ.pair_q(eu,labs[i][0],labs[j][0])
    return g.KJ.joint_check(constants,kind,a,b,radii[i],radii[j],q,ye)

def safe_write(path,report):
    pending=path.with_suffix(".new")
    pending.write_text(json.dumps(report,separators=(",",":"))+"\n")
    pending.replace(path)

if __name__ == '__main__':
    for i,checks in enumerate(necessary):
        path=out/f"Row{i:03}.json"
        if path.is_file():
            result=json.loads(path.read_bytes())
            assert result["row"]==i and result["candidate_sha256"]==sha256(raw).hexdigest()
            assert len(result["witnesses"])+len(result["needs_another_witness"])==len(checks)
        else:
            result={"row":i,"candidate_sha256":sha256(raw).hexdigest(),"witnesses":[],"needs_another_witness":[]}
            for kind,j in checks:
                y0,y1,ye=make_hint(i,j,kind)
                if test(kind,i,j,y0,y1,ye):
                    result["witnesses"].append([kind,j,g.enc(y0,y1,ye)])
                else:
                    a,b,e=make_hint(j,i,kind)
                    reversed_multiplier=[e[0],-e[1]] if kind=="O" else e
                    if test(kind,i,j,b,a,reversed_multiplier):
                        result["witnesses"].append([kind,j,g.enc(b,a,reversed_multiplier)])
                    else:
                        result["needs_another_witness"].append([kind,j])
            safe_write(path,result)
        for kind,_,_ in result["witnesses"]:
            shared["proved_"+kind]+=1
        for kind,_ in result["needs_another_witness"]:
            shared["missing_"+kind]+=1
        if i%16==0:
            print(i,dict(shared),flush=True)
    safe_write(out/"summary.json",dict(shared))
    print(dict(shared),flush=True)
