"""Reinstantiate the kernel-verified Seed3 full direct C1 assembly.

This generator records exact scalar feasibility and source substitutions;
actual seed-specific physical leaves and the final consumer still need Lean.
See export_seed_c1_verified_physical_templates.py for physical transport shapes.
"""
import argparse
import gzip
import hashlib
import json
import re
from fractions import Fraction as F
from pathlib import Path

from check_seed_atlas_cap_rows import ATLAS, EXPECTED_SHA256
from export_seed_c1_geometry import horizontal_record
from export_seed_c1_verified_physical_templates import values, sha, load

PREFIX="QatlibOpenQuestions.OpenQuestions.MUB6."
TAGS=("DirectBudget","ProjectionCancellation","UnitJetsThird","UnitJets","DirectEnvelope")
FB=1+F(1,10**10)

def rat(x):
    x=F(x)
    return f"{x.numerator}/{x.denominator}"

def up(x,q):
    x=F(x)
    return F(-(-x.numerator*q//x.denominator),q)

def scalars(b,p):
    d=p["direct"];assert d["passes"] is True
    v=values(b,p);w=v["W"];a,beta,x,r,tau=map(lambda k:F(d[k]),("u","beta","x","r","tau"))
    a0=F(b["tangent"]["op"]);da=up(b["tangent"]["proposal_gap"],10**6)
    hop=F(b["hessian"]["op"]);rr=F(b["hessian"]["residual_bound"])
    b0=FB*hop;db=FB*w*(rr+F(7,2)*da*(2*a0+da))
    rc=up(r,10**5);speed=up(a+rc*beta,1000)
    m3=w*(F(21,2)*(da*beta+a0*db)+5*da*(a*a+a0*a+a0*a0))
    m4=w*(7*da*(a**3+a*a*a0+a*a0*a0+a0**3)+F(21,2)*db*(beta+b0)+30*(da*(a+a0)*beta+a0*a0*db))
    m5=10*(7*w)*speed**3*beta+10*w*speed**5+15*(5*w)*beta**2*speed
    assert a0+da<=a and db+b0<=beta
    assert m3+v["third"]["total"]<=F(d["t3"])
    assert m4+v["fourth"]["total"]<=F(d["t4"])
    assert m5<=F(d["l5"])
    assert F(d["rate"])==w*F(7,2)*x*(a*r+beta*r*r/2+x*tau)
    return dict(W=w,W7_2=w*F(7,2),W7=w*7,W10=w*10,W5=5*w,
        direct={k:F(d[k]) for k in ("u","x","beta","tau","t3","t4","l5","gapP","gapU","r")},
        a0=a0,da=da,hop=hop,rc=rc,speed=speed,db=db,
        upper_third=m3+v["third"]["total"],upper_fourth=m4+v["fourth"]["total"],upper_fifth=m5)

def generate(base,packet,old_base,old_packet,template,joint,out,germ_batch):
    b,p=load(base),load(packet);ob,op=load(old_base),load(old_packet)
    assert p["source"]["base_sha256"]==sha(base) and b["seed"]==p["seed"]
    assert ob["seed"]==op["seed"]==3 and op["source"]["base_sha256"]==sha(old_base)
    seed=b["seed"];assert sha(ATLAS)==EXPECTED_SHA256
    a=horizontal_record(load(ATLAS)["seeds"], seed)
    old,new=scalars(ob,op),scalars(b,p)
    assert new["direct"]["r"]==F.from_float(float.fromhex(a["r"]))
    # The fixed proof shape binds all literal values used by arithmetic
    # lemmas. Source chart, C1 data and exact physical tensors are imports.
    pairs={}
    def bind(x,y,label):
        key=rat(x);val=rat(y)
        if key in pairs:assert pairs[key][0]==val,(key,pairs[key],val,label)
        pairs[key]=(val,label)
    for k in ("W","W7_2","W7","W10","W5","a0","da","hop","rc","speed"):bind(old[k],new[k],k)
    for k in ("u","x","beta","tau","t3","t4","l5","gapP","gapU"):
        bind(old["direct"][k],new["direct"][k],"direct."+k)
    pattern=re.compile(r"(?<![0-9/])(?:"+"|".join(re.escape(x) for x in sorted(pairs,key=len,reverse=True))+r")(?![0-9/])")
    out.mkdir(parents=True,exist_ok=True);mods=[];allcounts={x:0 for x in pairs}
    inputs=[(template/("SeedAtlasSeed0003"+tag+".lean"),PREFIX+"SeedAtlasSeed%04d"%seed+tag) for tag in TAGS]
    inputs += [(joint/"SeedThreeC1.lean",f"MUB6Joint.Seed{seed:04}C1"),(joint/"SeedThreeC1Audit.lean",f"MUB6Joint.Seed{seed:04}C1Audit")]
    for f,name in inputs:
        s=f.read_text()
        s=s.replace("SeedThreeC1",f"Seed{seed:04}C1").replace("Seed0003",f"Seed{seed:04}").replace("Record0003",f"Record{seed:04}")
        s=re.sub(r"\bSeed3\b",f"Seed{seed}",s)
        s=s.replace("SeedAtlasGermBatch0002to0004",germ_batch)
        counts={k:0 for k in pairs}
        def repl(m):
            counts[m[0]]+=1;allcounts[m[0]]+=1
            return pairs[m[0]][0]
        s=pattern.sub(repl,s)
        g=out/(name.rsplit(".",1)[-1]+".lean");g.write_text(s)
        mods.append(dict(module=name,isModule=name.startswith(PREFIX),source_sha256=sha(g),template_sha256=sha(f),
                         replacements={k: {"count":c,"value":pairs[k][0],"source":pairs[k][1]} for k,c in counts.items() if c}))
    assert all(allcounts.values()), (allcounts,pairs)
    def stringify(v):
        if isinstance(v,F):return str(v)
        if isinstance(v,dict):return {k:stringify(x) for k,x in v.items()}
        return v
    result=dict(scope="unverified assembly source candidates; actual physical imports and independent C1 audit remain",
                seed=seed,base_sha256=sha(base),packet_sha256=sha(packet),scalar_checks=stringify(new),modules=mods)
    (out/"direct-assembly-manifest.json").write_text(json.dumps(result,indent=2)+"\n")
    return result

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    for x in ("base","packet","old_base","old_packet","template","joint","out"):a.add_argument(x,type=Path)
    a.add_argument("--germ-batch",required=True)
    k=a.parse_args();print(json.dumps(generate(k.base,k.packet,k.old_base,k.old_packet,k.template,k.joint,k.out,k.germ_batch),indent=2))
