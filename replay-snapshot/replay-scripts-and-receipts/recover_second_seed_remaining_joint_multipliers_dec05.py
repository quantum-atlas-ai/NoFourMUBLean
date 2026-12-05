"""Find witnesses for initially unresolved relaxed-graph edges at the same physical bounds."""
from collections import Counter
from itertools import product
from pathlib import Path
import json

from replay_seed1_relaxed_required_joint_pairs_dec05 import g, graph, labs, make_hint, out, radii, safe_write, test

calibration=out/"extra-directions"
calibration.mkdir(exist_ok=True)
original_rH=make_hint.rH
values=(1.,.65,.8,.9,1.1,1.25,1.5)
variants=sorted(product(values,repeat=3),key=lambda xs:sum(abs(1-x) for x in xs))
counts=Counter()
for i in range(len(labs)):
    source=out/f"Row{i:03}.json"
    record=json.loads(source.read_bytes())
    missing=record["needs_another_witness"]
    if not missing:
        continue
    p=calibration/source.name
    if p.exists():
        result=json.loads(p.read_bytes())
        assert result["row"]==i and result["candidate_sha256"]==record["candidate_sha256"]
    else:
        result={"row":i,"candidate_sha256":record["candidate_sha256"],
                "witnesses":[],"needs_another_witness":[]}
        for kind,j in missing:
            si,sj=float(radii[i]),float(radii[j])
            tested=set()
            for f0,f1,ft in variants:
                make_hint.s[i]=si*f0
                make_hint.s[j]=sj*f1
                make_hint.rH=original_rH*ft
                y0,y1,ye=make_hint(i,j,kind)
                key=g.enc(y0,y1,ye)
                if key in tested:
                    continue
                tested.add(key)
                if test(kind,i,j,y0,y1,ye):
                    result["witnesses"].append([kind,j,key])
                    break
            else:
                result["needs_another_witness"].append([kind,j])
            make_hint.s[i]=si
            make_hint.s[j]=sj
            make_hint.rH=original_rH
        safe_write(p,result)
    for kind,_,_ in result["witnesses"]:
        counts["recovered_"+kind]+=1
    for kind,_ in result["needs_another_witness"]:
        counts["remaining_"+kind]+=1
    print(i,dict(counts),flush=True)
safe_write(calibration/"summary.json",dict(counts))
print(dict(counts),flush=True)
