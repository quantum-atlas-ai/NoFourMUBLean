"""Freeze the complete candidate graph and the exact joint witnesses needed to verify it."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

base=Path(__file__).resolve().parent
repo=Path(sys.argv[1])
notes=repo/"pursuits/mub6/notes"
source=base/"seed1-exact-relaxation-and-required-pairs.json.gz"
final=base/"seed1-ranked-from-exact-edges-relaxed-first-multipliers.json.gz"
raw=source.read_bytes()
candidate=json.loads(gzip.decompress(raw))
actual=json.loads(gzip.decompress(final.read_bytes()))
digest=sha256(raw).hexdigest()
assert actual["no_new_excluded_pairs"] and actual["physical_preflight_graph_sha256"]==digest
assert len(actual["orth"])==len(actual["cross"])==len(actual["ranks"])==783
n=len(actual["ranks"])
labels=(1<<n)-1
orth,cross=([int(v,16) for v in actual[k]] for k in ("orth","cross"))
masks=[int(v,16) for v in actual["masks"]]
domains=[int(v,16) for v in actual["domains"]]
ranks,choices=actual["ranks"],actual["choices"]
assert [d.bit_count() for d in domains]==[783,63] and len(masks)==458
assert len(choices)==5*n and all(0<=c<len(masks) for c in choices)
assert domains==[sum(1<<i for i,rank in enumerate(ranks) if rank>=k) for k in range(len(domains))]
for i in range(n):
    cover=0
    for v in choices[5*i:5*i+5]:
        cover |= masks[v]
    assert cross[i]&domains[ranks[i]]&~cover==0
    assert all((cross[i]>>j&1)==(cross[j]>>i&1) for j in range(i,n))
for mask in masks:
    assert all(not ((mask>>i&1) and mask&orth[i]) for i in range(n))
for k in ("orth","cross"):
    assert all((int(b,16)&~int(a,16))==0 for a,b in zip(actual[k],candidate[k],strict=True))
root=base/"seed1-relaxed-physical-pairs"
tables={"orth":[[] for _ in range(n)],"cross":[[] for _ in range(n)]}
counts={"orth":{"joint":0,"unresolved_kept":0},"cross":{"joint":0,"unresolved_kept":0}}
reader={"O":"orth","U":"cross"}
inputs={}
for i in range(n):
    f=root/f"Row{i:03}.json"
    b=f.read_bytes()
    j=json.loads(b)
    assert j["row"]==i and j["candidate_sha256"]==digest
    inputs[f.name]=sha256(b).hexdigest()
    for key,k,h in j["witnesses"]:
        kind=reader[key]
        assert i<k<n and h>0 and ((orth if kind=="orth" else cross)[i]>>k&1)==0
        tables[kind][i].append([k,hex(h)])
        counts[kind]["joint"]+=1
    for key,k in j["needs_another_witness"]:
        kind=reader[key]
        assert ((orth if kind=="orth" else cross)[i]>>k&1)==1
        counts[kind]["unresolved_kept"]+=1
for key,rel in zip(("orth","cross"),(orth,cross),strict=True):
    for row in tables[key]:
        assert row==sorted(row) and len(row)==len({j for j,_ in row})
    seen={(i,j) for i,row in enumerate(tables[key]) for j,_ in row}
    assert seen<=set(map(tuple,candidate["required_joint"][int(key=="cross")]))
    counts[key]["required_exclusions"]=sum(((labels^row)>>i).bit_count() for i,row in enumerate(rel))
    counts[key]["direct"]=counts[key]["required_exclusions"]-counts[key]["joint"]
    assert counts[key]["direct"]==candidate["counts"][key]["relaxed_absent"]-candidate["counts"][key]["relaxed_joint"]
assert counts["orth"]["joint"]==13523 and counts["cross"]["joint"]==30716
assert counts["orth"]["unresolved_kept"]==111 and counts["cross"]["unresolved_kept"]==92
tangent=base/"seed1-from-original-source-stagec/tangent-96-bits/T2Data.lean"
numeric=base/"seed1-canonical-generator-all"
labels_data=numeric/"L2Data.lean"
data=numeric/"Data.lean"
old_labels=(base/"seed1-from-original-source-stagec/numeric/L2Data.lean").read_text()
old_data=(base/"seed1-from-original-source-stagec/numeric/Data.lean").read_text()
assert old_labels.split("def labs2 : List Lab :=",1)[1]==labels_data.read_text().split("def labs2 : List Lab :=",1)[1]
assert old_data.split("def cfg :",1)[1]==data.read_text().split("def cfg :",1)[1]
assert tangent.read_bytes()==(numeric/"T2Data.lean").read_bytes()
physical=notes/"seed1-stagec-physical-graph.json.gz"
payload={"graph":actual,"ascending_pair_joint_hints":tables}
physical.write_bytes(gzip.compress((json.dumps(payload,separators=(",",":"))+"\n").encode(),mtime=0))
assert json.loads(gzip.decompress(physical.read_bytes()))==payload
result={"seed":1,"evidence":"independent exact integer/rational replay, pending Lean verification",
        "source_commit":"827b48379bf52fc0272654afe54f682f7eb77036",
        "source_geometry_sha256":"397d2222eca5342b49af4aa9106956455a31424fe2f4b456546030f3992ec48a",
        "source_label_centers":n,"ranked_round_sizes":[d.bit_count() for d in domains],
        "independent_masks":len(masks),
        "tangent_scale":96,"tangent_data_sha256":sha256(tangent.read_bytes()).hexdigest(),
        "label_data_sha256":sha256(labels_data.read_bytes()).hexdigest(),
        "base_data_sha256":sha256(data.read_bytes()).hexdigest(),
        "counts":counts,"graph_and_witnesses":{"file":physical.name,"sha256":sha256(physical.read_bytes()).hexdigest()},
        "published_graph_joint_counts_for_comparison":{k:candidate["counts"][k]["original_joint"] for k in counts}}
(notes/"seed1-stagec-physical-graph-preflight.json").write_text(json.dumps(result,indent=2)+"\n")
print(counts,result["graph_and_witnesses"],physical.stat().st_size)
