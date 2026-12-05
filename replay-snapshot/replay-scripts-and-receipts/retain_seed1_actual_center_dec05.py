"""Retain the original checked center and its actual Hadamard consumer."""
from hashlib import sha256
import json
from pathlib import Path
import re
from shutil import copy2

from continue_proofs_dec03 import t

project = t/"oq-mub6-70cd56c9"
branch = t.parent/"mub6-fourier-sc175-20261204"
base = Path("QatlibOpenQuestions/OpenQuestions/MUB6")
mod = base/"SeedAtlasSeedOnePhysicalCenter"
root = base/"CenterAtlasBatch/Record0001"
background = base/"FourierPilotPhysicalCenters"
notes = branch/"pursuits/mub6/notes"
job = "seed1-actual-physical-center-from-both-original-side-roots"

def read(path):
    return json.loads(path.read_bytes())

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def artifact(module):
    return project/".lake/build/lib/lean"/module.with_suffix(".olean")

def lean(module):
    return module.with_suffix(".lean")

def spelling(module):
    return ".".join(module.parts)

log,mark=(t/(job+ext) for ext in (".log",".exit"))
assert mark.read_text().strip()=="0" and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns
assert digest(project/"lake-manifest.json")==digest(branch/"lake-manifest.json")
assert digest(project/lean(background))==digest(branch/lean(background))
root_input=read(notes/"seed1-original-center-roots-kernel.json")
assert digest(project/lean(root))==root_input["center_source_sha256"]
assert digest(artifact(root))==root_input["center_olean_sha256"]

result=artifact(mod)
event=read(result.with_suffix(".trace"))
assert not event["synthetic"] and any(Path(p)==project/lean(mod) for p,_ in event["inputs"])
dep_list=read(project/".lake/build/ir"/mod.with_suffix(".setup.json"))["importArts"]
all_axioms=" ".join(line["message"] for line in event["log"])
theorem="QatlibOpenQuestions.MUB6.SeedAtlas.SeedOnePhysicalCenter.physical"
match=re.search(rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]",all_axioms)
assert match is not None
axioms=[a.strip() for a in match[1].split(",")]
assert set(axioms)=={"propext","Classical.choice","Quot.sound"}
imports={}
for module in (root,background):
    cache=Path(dep_list[spelling(module)][0][0])
    expected=read(artifact(module).with_suffix(".trace"))
    assert cache.name==expected["outputs"]["o"][0]
    sha=digest(cache)
    if module==root:
        assert sha==root_input["center_olean_sha256"]
    imports[spelling(module)]={"actual_olean_sha256":sha,"source_sha256":digest(project/lean(module))}
report={"source_seed":1,
        "scope":"The two original sides at the released center complete a flat six-by-six Hadamard with the specified original corner and signs.",
        "qatlib_revision":root_input["qatlib_revision"],"lean_toolchain":root_input["lean_toolchain"],
        "theorem":theorem,"axioms":axioms,"source_sha256":digest(project/lean(mod)),
        "olean_sha256":digest(result),"trace_sha256":digest(result.with_suffix(".trace")),
        "actual_imports":imports}
for module in (mod,root):
    dest=branch/lean(module)
    if dest.is_file():
        assert digest(dest)==digest(project/lean(module))
    else:
        dest.parent.mkdir(parents=True,exist_ok=True)
        copy2(project/lean(module),dest)
(notes/"seed1-original-physical-center-kernel.json").write_text(json.dumps(report,indent=2)+"\n")
print(theorem,report["olean_sha256"])
