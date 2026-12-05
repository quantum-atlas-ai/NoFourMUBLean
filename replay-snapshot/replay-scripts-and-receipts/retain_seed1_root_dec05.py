from pathlib import Path
import re
import gzip
import hashlib
import json
import subprocess

from continue_proofs_dec03 import t
p=t/"oq-mub6-70cd56c9"
repo=t.parent/"mub6-fourier-sc175-20261204"
notes=repo/"pursuits/mub6/notes"
library=Path("QatlibOpenQuestions/OpenQuestions/MUB6")
root=library/"CenterAtlasBatch/Record0001"
audit=library/"SeedAtlasSeedOneRootAudit"
provider=library/"SeedAtlasOrientedRootFromChecks"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def data(path):
    return json.loads(path.read_bytes())

def elected(key):
    exit=t/(key+".exit")
    log=t/(key+".log")
    assert exit.stat().st_mtime_ns>=log.stat().st_mtime_ns and exit.read_text().strip()=="0"

def trace(base):
    path=p/".lake/build/lib/lean"/base.with_suffix(".trace")
    result=data(path)
    assert not result["synthetic"]
    assert any(Path(a)==p/base.with_suffix(".lean") for a,_ in result["inputs"])
    return result,path

def import_record(consumer, dependency, expected):
    setup=data(p/".lake/build/ir"/consumer.with_suffix(".setup.json"))
    name=".".join(dependency.parts)
    artifact=Path(setup["importArts"][name][0][0])
    dep_trace=data(p/".lake/build/lib/lean"/dependency.with_suffix(".trace"))
    if expected:
        assert not dep_trace["synthetic"]
    assert artifact.name==dep_trace["outputs"]["o"][0]
    assert not expected or digest(expected)==digest(artifact)
    return digest(artifact)

elected("seed1-two-original-side-roots-at-published-center-on-current-lock")
elected("seed1-audit-two-original-center-side-roots")
root_trace,root_trace_path=trace(root)
audit_trace,audit_trace_path=trace(audit)
root_src=p/root.with_suffix(".lean")
root_obj=p/".lake/build/lib/lean"/root.with_suffix(".olean")
audit_obj=p/".lake/build/lib/lean"/audit.with_suffix(".olean")
line=notes/"seed1-original-center-sides.json.gz"
manifest_path=notes/"phase-atlas-all-center-witnesses-manifest.json.gz"
manifest=json.loads(gzip.decompress(manifest_path.read_bytes()))
inventory=json.loads(gzip.decompress((notes/"phase-atlas-all-center-lean-inputs.json.gz").read_bytes()))
line_sha=hashlib.sha256(gzip.decompress(line.read_bytes())).hexdigest()
assert manifest["record_line_sha256"][1]==[1,line_sha]
assert inventory["records"][1]==[1,root_src.stat().st_size,digest(root_src)]
prefix="QatlibOpenQuestions.MUB6.SeedAtlas.Trig.Record0001."
msg=" ".join(x["message"] for x in audit_trace["log"])
theorems={}
for thm in ("horizontal_oriented_root","vertical_oriented_root"):
    name=prefix+thm
    match=re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]",msg,re.S)
    assert match is not None, name
    axioms=[value.strip() for value in match[1].split(",") if value.strip()]
    assert set(axioms)<={"propext","Classical.choice","Quot.sound"}
    theorems[name]=axioms
provider_src=provider.with_suffix(".lean")
# Confirm the checker source in this build is exactly the source on the delivery branch.
assert digest(p/provider_src)==digest(repo/provider_src)
assert digest(p/"lake-manifest.json")==digest(repo/"lake-manifest.json")
packages={package["name"]:package["rev"] for package in data(p/"lake-manifest.json")["packages"]}
doc={
    "source_seed":1,
    "scope":"Unique oriented horizontal and vertical roots at the exact original center parameters.",
    "center_line_sha256":line_sha,
    "center_record_gzip_sha256":digest(line),
    "packed_witness_sha256":manifest["bundle_sha256"],
    "center_source_sha256":digest(root_src),
    "center_olean_sha256":digest(root_obj),
    "center_trace_sha256":digest(root_trace_path),
    "root_checker_source_sha256":digest(p/provider_src),
    "root_checker_origin":"Lake artifact cache",
    "root_checker_actual_import_olean_sha256":import_record(root,provider,None),
    "audit_actual_root_import_olean_sha256":import_record(audit,root,root_obj),
    "audit_olean_sha256":digest(audit_obj),
    "audit_trace_sha256":digest(audit_trace_path),
    "qatlib_revision":packages["Qatlib"],
    "lean_toolchain":(p/"lean-toolchain").read_text().strip(),
    "theorems":theorems,
}
(notes/"seed1-original-center-roots-kernel.json").write_text(json.dumps(doc,indent=2)+"\n")
print("retained",len(theorems),"root audits",doc["center_olean_sha256"])
