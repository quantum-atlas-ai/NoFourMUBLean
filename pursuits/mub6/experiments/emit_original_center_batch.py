"""Emit exact pinned center records plus physical-center consumers in batches.

The 2775-line archive and every generated original Lean source are checked
against the original inventories. Batching changes only module boundaries;
all per-record namespaces and propositions stay intact.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re

from export_atlas_center_records import module
from check_seed_atlas_cap_rows import EXPECTED_SHA256

ROOT=Path(__file__).resolve().parents[3]
NOTES=ROOT/"pursuits/mub6/notes"
SCOPE="QatlibOpenQuestions.MUB6.SeedAtlas"


def sha(raw):return hashlib.sha256(raw).hexdigest()


def generate(bundle,output,start,stop):
    raw=bundle.read_bytes()
    manifest=json.loads(gzip.decompress((NOTES/"phase-atlas-all-center-witnesses-manifest.json.gz").read_bytes()))
    inventory=json.loads(gzip.decompress((NOTES/"phase-atlas-all-center-lean-inputs.json.gz").read_bytes()))
    if sha(raw)!=manifest["bundle_sha256"] or manifest["bundle_sha256"]!=inventory["bundle_sha256"]:
        raise ValueError("center archive digest mismatch")
    if not 0<=start<stop<=2775 or manifest["original_atlas_sha256"]!=EXPECTED_SHA256:
        raise ValueError("unexpected record interval or atlas")
    expected=dict(manifest["record_line_sha256"])
    records=[]
    with gzip.open(bundle,"rb") as stream:
        for i,line in enumerate(stream):
            if i>=stop:break
            if i<start:continue
            r=json.loads(line)
            if r["seed"]!=i or r["record"]["seed_index"]!=i or sha(line)!=expected[i]:
                raise ValueError(f"record identity mismatch at {i}")
            body=module(r["record"],expected[i])
            if inventory["records"][i]!=[i,len(body.encode()),sha(body.encode())]:
                raise ValueError(f"original generated source mismatch at {i}")
            if r["record"]["source_orientation"]!=1:
                raise ValueError("physical-center template requires the recorded positive orientation")
            records.append((i,body,line))
    if [i for i,_,_ in records]!=list(range(start,stop)):
        raise ValueError("incomplete source interval")
    output.mkdir(parents=True,exist_ok=True)
    header="""module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasOrientedRootFromChecks
public import Mathlib.LinearAlgebra.Matrix.Notation
public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierPilotPhysicalCenters
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

@[expose] public section
"""
    template=(ROOT/"QatlibOpenQuestions/OpenQuestions/MUB6/SeedAtlasSeedOnePhysicalCenter.lean").read_text()
    old=SCOPE+".SeedOnePhysicalCenter"
    template=template[template.index("namespace "+old):]
    batch=[header];audit=[];inputs={}
    for i,body,line in records:
        tag=f"Record{i:04}"
        ns=SCOPE+".Trig."+tag
        original=body[body.index("namespace "+ns):]
        phys=template.replace(old,SCOPE+".PhysicalCenter."+tag).replace("Trig.Record0001","Trig."+tag).replace("original index 1",f"original index {i}")
        batch.extend([f"\n/-! Source record {i}; original line SHA-256 {sha(line)}. -/\n",original,
                      "\nset_option autoImplicit false\nset_option warningAsError true\n",phys])
        audit.extend([ns+".horizontal_oriented_root",ns+".vertical_oriented_root",SCOPE+".PhysicalCenter."+tag+".physical"])
        inputs[str(i)]={"record_line_sha256":sha(line),"original_source_sha256":sha(body.encode()),"original_source_bytes":len(body.encode())}
    q=chr(96)*2
    batch.append("\nrun_cmd do\n  for decl in ["+", ".join(q+n for n in audit)+"] do\n"
                 '    let axs ← Lean.collectAxioms decl\n    Lean.logInfo m!"{decl}: {axs}"\n'
                 '    for ax in axs do\n      unless #['+", ".join(q+n for n in ["propext","Classical.choice","Quot.sound"])+
                 '].contains ax do throwError "unexpected axiom {ax}"\n')
    f=output/f"Batch{start:04}to{stop:04}.lean";f.write_text("\n".join(batch))
    result={"scope":"Exact generated center roots and physical consumers; candidate until kernel verification",
            "bundle_sha256":sha(raw),"interval":[start,stop],"source_sha256":sha(f.read_bytes()),
            "records":inputs,"declarations":audit}
    f.with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n")
    return f


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("bundle",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--start",type=int,required=True)
    p.add_argument("--stop",type=int,required=True)
    a=p.parse_args()
    print(generate(a.bundle,a.output,a.start,a.stop))
