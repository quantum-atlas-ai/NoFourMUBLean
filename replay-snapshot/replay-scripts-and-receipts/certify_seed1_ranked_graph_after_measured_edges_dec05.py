"""Retain unresolved edges and re-run the ranked cover on the physically supported graph."""
from hashlib import sha256
from pathlib import Path
from time import monotonic
import gzip
import json
import sys

from continue_proofs_dec03 import t
repo=t.parent/"mub6-fourier-sc175-20261204"
sys.path.insert(0,str(repo/"pursuits/mub6/experiments"))
from export_seed1_stagec_coloring import source_graph
from export_sc175_color_cover import ranked_cover

preflight = t/"seed1-exact-relaxation-and-required-pairs.json.gz"
archive = preflight.read_bytes()
data = json.loads(gzip.decompress(archive))
n=len(data["orth"])
assert n==783
before=[list(map(lambda v:int(v,16),data[key])) for key in ("orth","cross")]
global_inputs=sha256(archive).hexdigest()
ordered=[{},{}]
failures=[[],[]]
row_root=t/"seed1-relaxed-physical-pairs"
assert (row_root/"summary.json").is_file()
for i in range(n):
    entry=json.loads((row_root/f"Row{i:03d}.json").read_bytes())
    assert entry["row"]==i and entry["candidate_sha256"]==global_inputs
    for kind,j,hint in entry["witnesses"]:
        k=int(kind=="U")
        assert 0<=i<j<n and (i,j) not in ordered[k] and hint>0
        ordered[k][i,j]=hint
    for kind,j in entry["needs_another_witness"]:
        assert 0<=i<j<n
        failures[int(kind=="U")].append((i,j))
assert [len(d) for d in failures]==[111,92]
for witnessed,missing,required in zip(ordered,failures,data["required_joint"],strict=True):
    assert set(witnessed).isdisjoint(missing)
    assert set(witnessed)|set(missing)==set(map(tuple,required))

def add_unresolved(graph,missing):
    result=graph.copy()
    for i,j in missing:
        result[i] |= 1<<j
        result[j] |= 1<<i
    return result

released=source_graph()
for name,o,u in (
       ("relaxed",add_unresolved(before[0],failures[0]),add_unresolved(before[1],failures[1])),
       ("released-orth",add_unresolved(released[0],failures[0]),add_unresolved(before[1],failures[1])),
       ("released-cross",add_unresolved(before[0],failures[0]),add_unresolved(released[1],failures[1])),
       ("released-both",add_unresolved(released[0],failures[0]),add_unresolved(released[1],failures[1])),
):
    clock=monotonic()
    try:
        rank,domain,masks,choices=ranked_cover(o,u)
    except ValueError as exc:
        if "did not exhaust" not in str(exc):
            raise
        print(name,"ranked pruning stalled",int(monotonic()-clock),flush=True)
        continue
    pure=all(all(before[k][i] & ~row == 0 for i,row in enumerate(graph))
             for k,graph in enumerate((o,u)))
    report={"seed":1,"physical_preflight_graph_sha256":global_inputs,"variant":name,
            "orth":list(map(hex,o)),"cross":list(map(hex,u)),
            "ranks":rank,"domains":list(map(hex,domain)),"masks":list(map(hex,masks)),
            "choices":choices,"unresolved_edges_retained":list(map(len,failures)),
            "no_new_excluded_pairs":pure}
    packed=gzip.compress(json.dumps(report,separators=(",",":")).encode(),mtime=0)
    dest=t/f"seed1-ranked-from-exact-edges-{name}.json.gz"
    dest.write_bytes(packed)
    print(name,[d.bit_count() for d in domain],len(masks),pure,dest.name,flush=True)
    if pure:
        break
