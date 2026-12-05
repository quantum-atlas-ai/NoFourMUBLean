"""Keep the published label graph proof as the measured physical graph is enlarged."""
from hashlib import sha256
from itertools import chain,repeat,islice
from time import monotonic
import gzip
import json
import sys

from continue_proofs_dec03 import t
repo=t.parent/"mub6-fourier-sc175-20261204"
sys.path.insert(0,str(repo/"pursuits/mub6/experiments"))
from export_stagec_seed0_graph import bits,greedy_cover,saturation_cover,merge_classes

candidate=t/"seed1-exact-relaxation-and-required-pairs.json.gz"
raw=candidate.read_bytes()
graph=json.loads(gzip.decompress(raw))
digest=sha256(raw).hexdigest()
stage=t/"seed1-relaxed-physical-pairs"
order=len(graph["orth"])
origin_masks=[int(x,16) for x in graph["masks"]]
cache = [[origin_masks[k] for k in graph["choices"][5*i:5*i+5]] for i in range(order)]

def adapt(orth,scope,colors):
    independent=[]
    covered=0
    for m in colors:
        need=m&scope
        chosen=0
        while need:
            bit=need&-need
            v=bit.bit_length()-1
            if not orth[v]&bit:
                chosen|=bit
            need&=~(bit|orth[v])
        independent.append(chosen)
        covered|=chosen
    remainder=scope&~covered
    for v in sorted(bits(remainder),key=lambda i:(-(orth[i]&remainder).bit_count(),i)):
        available=[k for k,m in enumerate(independent) if not orth[v]&m]
        if not available:
            return None
        least_conflicts=min(available,key=lambda k:((orth[v]&independent[k]).bit_count(),independent[k].bit_count()))
        independent[least_conflicts]|=1<<v
    return independent

def generate(orth,cross):
    n=len(orth);current=(1<<n)-1
    ranks=[None]*n;domains=[];scopes=[None]*n;covers=[None]*n
    while current:
        remaining=current
        for i in bits(current):
            scope=cross[i]&current
            result=adapt(orth,scope,cache[i])
            if result is None:
                result=greedy_cover(orth,scope)
                if len(result)>5:
                    result=saturation_cover(orth,scope)
            if len(result)<=5:
                remaining ^= 1<<i
                ranks[i],scopes[i],covers[i]=len(domains),scope,result or [0]
        print(current.bit_count(),"->",remaining.bit_count(),flush=True)
        if remaining==current:
            return None
        domains.append(current)
        current=remaining
    masks,chosen=merge_classes(orth,scopes,covers)
    choices=[k for cs in chosen for k in islice(chain(cs,repeat(cs[-1])),5)]
    return ranks,domains,masks,choices

def load_failures(use_new):
    if use_new:
        assert (stage/"extra-directions/summary.json").is_file()
    failures=[[],[]]
    for i in range(order):
        file=stage/f"Row{i:03d}.json"
        stage1=json.loads(file.read_bytes())
        assert stage1["row"]==i and stage1["candidate_sha256"]==digest
        missing=stage1["needs_another_witness"]
        q=stage/"extra-directions"/file.name
        if use_new and q.exists():
            stage2=json.loads(q.read_bytes())
            assert stage2["row"]==i and stage2["candidate_sha256"]==digest
            assert set(map(tuple,missing))=={(kind,j) for kind,j,_ in stage2["witnesses"]}|set(map(tuple,stage2["needs_another_witness"]))
            missing=stage2["needs_another_witness"]
        for kind,j in missing:
            failures[int(kind=="U")].append((i,j))
    return failures

def main():
    recovered="--use-recovered" in sys.argv
    relations=[[int(x,16) for x in graph[key]] for key in ("orth","cross")]
    failures=load_failures(recovered)
    print("retained",list(map(len,failures)),flush=True)
    for rel,edges in zip(relations,failures,strict=True):
        for i,j in edges:
            rel[i]|=1<<j
            rel[j]|=1<<i
    clock=monotonic()
    proofs=generate(*relations)
    if proofs is None:
        print("the enlarged graph needs a different rank or more physical witnesses",flush=True)
        return
    rank,domain,masks,choices=proofs
    result={"seed":1,"physical_preflight_graph_sha256":digest,
            "variant":"relaxed-with-recovered" if recovered else "relaxed-first-multipliers",
            "orth":list(map(hex,relations[0])),"cross":list(map(hex,relations[1])),
            "ranks":rank,"domains":list(map(hex,domain)),"masks":list(map(hex,masks)),
            "choices":choices,"unresolved_edges_retained":list(map(len,failures)),
            "no_new_excluded_pairs":True}
    encoded=gzip.compress(json.dumps(result,separators=(",",":")).encode(),mtime=0)
    (t/f"seed1-ranked-from-exact-edges-{result['variant']}.json.gz").write_bytes(encoded)
    print([d.bit_count() for d in domain],len(masks),"seconds",round(monotonic()-clock,1),flush=True)

if __name__=="__main__":
    main()
