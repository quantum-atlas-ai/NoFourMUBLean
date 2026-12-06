"""Prepare an independently writable physical tensor-entry replay lane.

Source files, finite indices, and numeric reference modules are identical to
the original generated candidates.  Merge only actual compatible import
families; validate numeric and physical receipts before submitting Lean.
"""
import argparse,hashlib,json,shutil
from pathlib import Path

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def prepare(kind,source,numeric,physical,out,runner):
    out.mkdir(parents=True,exist_ok=True)
    base=json.loads((physical/"setups/SharpPhysicalInputs.json").read_text())
    receipt=json.loads((physical/"receipts.json").read_text())["SharpPhysicalInputs"]
    obj=physical/"objects/SharpPhysicalInputs.olean"
    assert receipt["actual_return_code"]==0 and receipt["object"]==sha(obj)
    base["importArts"]["MUB6Joint.SharpPhysicalInputs"]=[[str(obj.resolve())]]
    nm=json.loads((numeric/"manifest.json").read_text())["modules"]
    nr=json.loads((numeric/"receipts.json").read_text())
    qq=json.loads((numeric/"setups"/(kind+"Numeric.json")).read_text())
    for k,v in qq["importArts"].items():
        if k in base["importArts"] and base["importArts"][k]!=v:
            assert [sha(Path(x))for g in base["importArts"][k]for x in g]==[sha(Path(x))for g in v for x in g],k
        else:base["importArts"][k]=v
    for n,v in nm.items():
        if n!="WRows" and not n.startswith(kind):continue
        o=numeric/"objects"/(n+".olean")
        assert nr[n]["actual_return"]==0 and sha(o)==nr[n]["object"]
        assert sha(numeric/(n+".lean"))==v["source_sha256"]==nr[n]["identity"]["source"]
        assert sha(numeric/"setups"/(n+".json"))==nr[n]["identity"]["setup"]
        base["importArts"][v["module"]]=[[str(o.resolve())]]
    (out/"base.setup.json").write_text(json.dumps(base,sort_keys=True))
    m=json.loads((source/"manifest.json").read_text())
    chosen={n:v for n,v in m["modules"].items() if n.startswith(kind)}
    assert len(chosen)>=32 and kind+"Physical" in chosen
    for n,v in chosen.items():
        p=source/(n+".lean")
        assert sha(p)==v["source_sha256"]
        if p.resolve()!=(out/p.name).resolve(): shutil.copyfile(p,out/p.name)
    m["modules"]=chosen
    m["kind"]=kind
    m["original_entry_count"]={"C":84,"D":441,"A2":336,"T3":64,"T4":256}[kind]*30
    (out/"manifest.json").write_text(json.dumps(m,indent=2)+"\n")
    s=runner.read_text().replace("base=B/'seed3-fine-center-candidate/FineLeft.setup.json'","base=D/'base.setup.json'").replace("if stem.startswith('Physical') or stem=='Final':break","if False:break")
    (out/"run.py").write_text(s)
    print(kind,len(chosen),"compatible import families",len(base["importArts"]),"setup",sha(out/"base.setup.json"))
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("kind",choices=["C","D","A2","T3","T4"])
    for k in ("source","numeric","physical","out","runner"):p.add_argument(k,type=Path)
    a=p.parse_args();prepare(a.kind,a.source,a.numeric,a.physical,a.out,a.runner)
