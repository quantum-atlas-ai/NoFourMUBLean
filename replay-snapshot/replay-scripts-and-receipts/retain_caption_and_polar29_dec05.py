"""Retain the named kernel objects for the published 2346 cubic cover and 48 polar spheres."""
import gzip
import hashlib
import json
from pathlib import Path
import re
from shutil import copy2
import sys

from continue_proofs_dec03 import r,t,w

repo=Path(sys.argv[1])
notes=repo/"pursuits/mub6/notes"
rel=Path("QatlibOpenQuestions/OpenQuestions/MUB6/PolarAtlasBatch")
sys.path.insert(0,str(w/"pursuits/mub6/experiments"))
from assemble_phase_atlas_polar import inspect

ALLOW={"propext","Classical.choice","Quot.sound"}

def read(p):
    return json.loads(p.read_bytes())

def write(p,doc):
    data=json.dumps(doc,indent=2)+"\n"
    if not p.exists() or p.read_text()!=data:
        temp=p.with_suffix(".new")
        temp.write_text(data)
        temp.replace(p)

def dig(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def audit(source,obj,thm):
    trace=read(obj.with_suffix(".trace"))
    assert not trace["synthetic"] and any(Path(a)==source for a,_ in trace["inputs"]),source
    msg=" ".join(x["message"] for x in trace["log"])
    report=re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]",msg,re.S)
    assert report is not None,thm
    axioms=[a.strip() for a in report[1].split(",") if a.strip()]
    assert set(axioms)<=ALLOW,thm
    return {"source_sha256":dig(source),"olean_sha256":dig(obj),"axioms":axioms}

def elected(key):
    exit=t/(key+".exit")
    log=t/(key+".log")
    assert exit.stat().st_mtime_ns>=log.stat().st_mtime_ns and exit.read_text().strip()=="0"

def polar():
    elected("polar-local-batch29")
    path=notes/"phase-atlas-polar-local-continuation.json"
    j=read(path)
    if any(b["batch"]==29 for b in j["batches"]):
        assert j["batches"][-1]["source_interval"]==[1450,1498]
        return
    inventory=notes/"phase-atlas-polar-lean-inputs.json.gz"
    assert dig(inventory)==j["inventory_sha256"]
    with gzip.open(inventory,"rt") as f:
        published=json.load(f)["records"]
    historical=set()
    for path_ in (notes/"phase-atlas-polar-kernel").glob("*.json.gz"):
        with gzip.open(path_,"rt") as f:
            doc=json.load(f)
        assert doc["input_inventory_sha256"]==j["inventory_sha256"]
        historical.update(doc["records"])
    historical.update(f"Seed{i:04}" for i in read(notes/"phase-atlas-polar-resume.json")["local_indices"])
    assert len(historical)==854
    ids={f"Seed{i:04}" for i in (2346,2569,2598,2634)}
    previous=historical | ids | {k for b in j["batches"] for k in b["records"]}
    assert len(previous)==j["all_distinct_spheres"]==1098
    assert j["batches"][-1]["source_interval"][1]==1450
    pin,=[p["rev"] for p in read(r/"lake-manifest.json")["packages"] if p["name"]=="Qatlib"]
    assert pin==j["qatlib_revision"] and (r/"lean-toolchain").read_text().strip()==j["lean_toolchain"]
    receipts=read(t/"polar-local-batch29-receipt.json")
    tags=[f"Seed{i:04}" for i in range(1450,1498)]
    assert set(receipts)==set(tags) and not (set(tags)&previous)
    results={}
    for tag in tags:
        source=r/rel/tag/"Result.lean"
        obj=r/".lake/build/lib/lean"/rel/tag/"Result.olean"
        exact=audit(source,obj,j["theorem_pattern"].format(record=tag))
        assert receipts[tag]["input"]==published[tag]==inspect(source.parent)
        assert exact["olean_sha256"]==receipts[tag]["olean_sha256"]
        results[tag]={k:exact[k] for k in ("source_sha256","olean_sha256")}
    j["batches"].append({"batch":29,"source_interval":[1450,1498],"records":results})
    j["new_distinct_spheres"]+=len(results)
    j["all_distinct_spheres"]=len(previous)+len(results)
    write(path,j)
    print("polar spheres",len(results),j["all_distinct_spheres"])

def cubic():
    elected("group00-2346-complete-checked-weighted-cubic-tree")
    base=t/"group00-geometry-qa"
    bundle="MUB6Joint.PilotBox.Cap2346CubicCap"
    imp=Path(bundle.replace(".","/"))
    source=base/imp/"Complete.lean"
    obj_dir=base/".lake/build/lib/lean"/imp
    obj=obj_dir/"Complete.olean"
    proof=audit(source,obj,bundle+".checked")
    setup=read(base/".lake/build/ir"/imp/"Complete.setup.json")["importArts"]
    parts={}
    for k in range(15):
        name=f"Part{k:02}"
        evidence=audit(base/imp/(name+".lean"),obj_dir/(name+".olean"),f"{bundle}.pass{k:02}")
        actual,=[base/Path(x) for files in setup[bundle+"."+name] for x in files if x.endswith(".olean")]
        assert evidence["olean_sha256"]==dig(actual)
        parts[name]=evidence
    exact=notes/"fourier-2346-cap1-weighted-cubic.json"
    spec=read(exact)
    assert (spec["source"],spec["cap"],spec["target"],spec["norm_limit"])==(2346,1,2711,13806)
    output={"source_seed":spec["source"],"cap":spec["cap"],"target_seed":spec["target"],
            "norm_limit":spec["norm_limit"],"lean_toolchain":(base/"lean-toolchain").read_text().strip(),
            "mathlib_revision":next(p["rev"] for p in read(base/"lake-manifest.json")["packages"] if p["name"]=="mathlib"),
            "theorem":bundle+".checked","analytic_consumer":bundle+".on_cap",
            "checked_theorem_scope":"Boolean subdivision on the published cap's cubic tensor bounds",
            "checked_certificate":proof,"actual_part_imports":parts,
            "arithmetic_receipt_sha256":dig(exact),"physical_consumer_status":"pending Lean verification"}
    write(notes/"fourier-2346-cap1-weighted-cubic-kernel.json",output)
    print(output["theorem"],len(parts),proof["olean_sha256"])

if __name__=="__main__":
    polar()
    cubic()
