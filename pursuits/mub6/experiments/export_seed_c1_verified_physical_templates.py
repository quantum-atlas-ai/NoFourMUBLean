"""Instantiate six already verified Seed3 physical-transport proof shapes.

This emits candidates, not proofs. It deliberately requires the proven shape's
same component precision and source orientation. Physical estimates remain
separately checked actual Seed-specific imports; no constants are inherited
from the template's numerical data.
"""
import argparse
import gzip
import hashlib
import json
import re
from fractions import Fraction as F
from pathlib import Path

PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6."
TAGS=("PhysicalJacobian","TangentPhysicalBridge","RawThirdBound","RawThirdLine","RawFourthBound","RawFourthLine")

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p): return json.loads(gzip.decompress(p.read_bytes()))
def q(x):
    f=F(x)
    return f"{f.numerator}/{f.denominator}" if f.denominator!=1 else str(f.numerator)

def values(b,p):
    d={"W":F(b["lower"]["W"]),"mu":F(b["lower"]["mu"]),"delta":F(b["lower"]["delta"]),
       "A_error":F(p["left"]["A_error"]),"W_error":F(p["left"]["W_error"])}
    for k in ("third","fourth"):
        z=p[k]
        d[k]={"raw_error":F(z["raw_error"]),"raw_bound":F(z["raw_bound"]),
              "projected_bound":F(z["projected"]["bound"]),"round_error":F(z["round_error"])}
        a=d[k]
        a["total"]=a["projected_bound"]+a["round_error"]+d["W"]*a["raw_error"]+d["W_error"]*a["raw_bound"]
    return d

def generate(base,packet,old_base,old_packet,template,out):
    b,p=load(base),load(packet);ob,op=load(old_base),load(old_packet)
    assert ob["seed"]==op["seed"]==3 and op["source"]["base_sha256"]==sha(old_base)
    seed=b["seed"];assert seed==p["seed"] and p["source"]["base_sha256"]==sha(base)
    v=values(b,p);old=values(ob,op)
    assert v["delta"]==old["delta"]==F(1,4096), "different component box requires new proof shape"
    assert v["mu"]>26*v["delta"] and v["W"]*(v["mu"]-26*v["delta"])>=1
    out.mkdir(parents=True,exist_ok=True);mods=[]
    for tag in TAGS:
        f=template/("SeedAtlasSeed0003"+tag+".lean");s=f.read_text()
        s=s.replace("Seed0003",f"Seed{seed:04}").replace("Record0003",f"Record{seed:04}")
        s=re.sub(r"\bSeed3\b",f"Seed{seed}",s)
        if tag=="PhysicalJacobian":
            keys=("mu","W","A_error","W_error");pairs={q(old[k]):q(v[k]) for k in keys}
        elif tag=="TangentPhysicalBridge":
            pairs={q(old["W"]):q(v["W"])}
        else:
            k="third" if "Third" in tag else "fourth"
            keys=("raw_error","raw_bound","projected_bound","round_error","total") if tag.endswith("Bound") else ("total",)
            pairs={q(old[k][x]):q(v[k][x]) for x in keys}
            if tag.endswith("Bound"):
                pairs.update({q(old[x]):q(v[x]) for x in ("W","W_error")})
        # One simultaneous whole-rational replacement, never cascade into
        # a later pair or match part of a larger fraction.
        pattern=re.compile(r"(?<![0-9/])(?:"+"|".join(re.escape(x) for x in sorted(pairs,key=len,reverse=True))+r")(?![0-9/])")
        counts={k:0 for k in pairs}
        def repl(m):
            counts[m[0]]+=1
            return pairs[m[0]]
        s=pattern.sub(repl,s)
        assert all(counts.values()),(tag,pairs,counts)
        g=out/(f"SeedAtlasSeed{seed:04}"+tag+".lean");g.write_text(s)
        mods.append(dict(module=PREFIX+g.stem,source_sha256=sha(g),template_sha256=sha(f),
                         replacement_counts=counts,scalar_bindings=pairs))
    result=dict(scope="Candidate physical transports instantiated from verified proof shapes; actual seed-specific numeric imports must be checked.",
                seed=seed,base_sha256=sha(base),packet_sha256=sha(packet),modules=mods)
    (out/"physical-template-manifest.json").write_text(json.dumps(result,indent=2)+"\n")
    return result

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    for x in ("base","packet","old_base","old_packet","template","out"):a.add_argument(x,type=Path)
    k=a.parse_args();print(json.dumps(generate(k.base,k.packet,k.old_base,k.old_packet,k.template,k.out),indent=2))
