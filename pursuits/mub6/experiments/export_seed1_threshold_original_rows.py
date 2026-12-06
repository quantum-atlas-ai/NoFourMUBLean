"""Generate original Seed1 row declarations with verified integer-cut transport.

This changes only imports and proof bodies, retaining every original hint,
graph bit and declaration. The target directory is separate from the pinned
raw source; ThresholdBridge must be verified against the exact full label and
radius tables before the rows can be used.
"""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile
from export_seed1_cached_original_rows import generate as cached

PREFIX="KernelAtlas.Seed1Check.PhysicalPairs"
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def write_once(p,s):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():
        if p.read_text()!=s:raise ValueError(f"immutable source differs: {p}")
    else:p.write_text(s)
def generate(original,out,start,stop):
    out.mkdir(parents=True,exist_ok=True)
    jobs=[]
    with tempfile.TemporaryDirectory(prefix="seed1-cached-") as d:
        tmp=Path(d);m=cached(original,tmp,start,stop)
        for j in m["modules"]:
            if j["module"].endswith(".CachedBridge"):continue
            rel=Path(*j["module"].split(".")).with_suffix(".lean");src=tmp/rel;f=out/rel
            s=src.read_text()
            assert sha(src)==j["source_sha256"]
            if "row" in j:
                assert s.startswith("import "+PREFIX+".CachedBridge\n")
                s=s.replace(PREFIX+".CachedBridge",PREFIX+".ThresholdBridge",1).replace("exact cached_segment","exact threshold_segment")
                assert s.replace(PREFIX+".ThresholdBridge",PREFIX+".CachedBridge",1).replace("exact threshold_segment","exact cached_segment")==src.read_text()
            write_once(f,s)
            jobs.append(dict(j,source_sha256=sha(f),cached_source_sha256=sha(src)))
    r=dict(scope="original Seed1 row declarations, proof-only integer cut transport",start=start,stop=stop,modules=jobs)
    (out/"threshold-row-manifest.json").write_text(json.dumps(r,indent=2)+"\n")
    return r

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__);a.add_argument("original",type=Path);a.add_argument("out",type=Path)
    a.add_argument("--start",type=int,required=True);a.add_argument("--stop",type=int,required=True)
    k=a.parse_args();print(json.dumps(generate(k.original,k.out,k.start,k.stop),indent=2))
