"""Freeze the actual audited seed 1 germ and the weighted Cap001 remainder."""
from hashlib import sha256
import json
from pathlib import Path
import re
from shutil import copy2

from continue_proofs_dec03 import t
r=t.parent/"mub6-fourier-sc175-20261204"
notes=r/"pursuits/mub6/notes"
oq=t/"oq-mub6-70cd56c9"
joint=t/"group00-geometry-qa"
olean=Path(".lake/build/lib/lean")
ir=Path(".lake/build/ir")
base=Path("QatlibOpenQuestions/OpenQuestions/MUB6")

def read(p): return json.loads(p.read_bytes())
def dig(p): return sha256(p.read_bytes()).hexdigest()

def confirmed(job):
    a,b=(t/(job+ext) for ext in (".log",".exit"))
    assert b.read_text().strip()=="0" and b.stat().st_mtime_ns>=a.stat().st_mtime_ns

def attrs(project,module,deps,theorems):
    src=project/module.with_suffix(".lean")
    obj=project/olean/module.with_suffix(".olean")
    trace=obj.with_suffix(".trace")
    x=read(trace)
    assert not x["synthetic"] and any(Path(a)==src for a,_ in x["inputs"])
    setup=read(project/ir/module.with_suffix(".setup.json"))["importArts"]
    imports={}
    for m in deps:
        n=".".join(m.parts)
        art=Path(setup[n][0][0])
        assert art.name==read(project/olean/m.with_suffix(".trace"))["outputs"]["o"][0]
        imports[n]={"source_sha256":dig(project/m.with_suffix(".lean")),"olean_sha256":dig(art)}
    msg=" ".join(a["message"] for a in x["log"])
    logic={}
    for theorem in theorems:
        m=re.search(rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]",msg)
        assert m,theorem
        used=[a.strip() for a in m[1].split(",") if a.strip()]
        assert set(used)=={"propext","Classical.choice","Quot.sound"}
        logic[theorem]=used
    return {"source_sha256":dig(src),"olean_sha256":dig(obj),
            "trace_sha256":dig(trace),"actual_imports":imports,"axioms":logic,
            "lean_toolchain":(project/"lean-toolchain").read_text().strip()}

def retain(name,data):
    (notes/name).write_text(json.dumps(data,indent=2)+"\n")

confirmed("seed1-analytic-physical-germ-from-original-two-sides")
germ=base/"SeedAtlasSeedOneGerm"
source=germ.with_suffix(".lean")
center=base/"CenterAtlasBatch/Record0001"
phys=base/"FourierPilotPhysicalCenters"
sid=base/"SeedAtlasSideGerm"
enclosure=base/"SeedAtlasSourceEnclosure"
theorem="QatlibOpenQuestions.MUB6.SeedAtlas.SeedOneGerm.physical_germ"
report=attrs(oq,germ,[center,phys,sid,enclosure],[theorem])
for m in (center,phys,sid,enclosure):
    assert dig(oq/m.with_suffix(".lean"))==dig(r/m.with_suffix(".lean")),m
assert report["actual_imports"][".".join(center.parts)]["olean_sha256"]==read(
    notes/"seed1-original-center-roots-kernel.json")["center_olean_sha256"]
assert dig(oq/"lake-manifest.json")==dig(r/"lake-manifest.json")
pin,=[p["rev"] for p in read(oq/"lake-manifest.json")["packages"] if p["name"]=="Qatlib"]
report.update(source_seed=1,qatlib_revision=pin,
              scope="At the published seed 1 parameters, both oriented analytic sides give a continuous physical Hadamard germ in any original parameter frame.")
copy2(oq/source,r/source)
retain("seed1-original-physical-germ-kernel.json",report)

confirmed("group00-2346-physical-weighted-third-normal-jet-and-budget")
pilot=Path("MUB6Joint/PilotBox")
jets=pilot/"Cap2346WeightedJets"
prefix="MUB6Joint.PilotBox.Cap2346WeightedJets"
report=attrs(joint,jets,[pilot/m for m in ("Cap2346GramFactor","WeightedGramJets","QuadraticJetMajorant")],
            [f"{prefix}.{name}" for name in ("weighted_jet","third_bound","correction_bound")])
lib,=[p["rev"] for p in read(joint/"lake-manifest.json")["packages"] if p["name"]=="mathlib"]
report.update(source_seed=2346,source_cap=1,target_seed=2711,mathlib_revision=lib,
    scope="The actual frozen Gram projection in the normal third derivative gives a uniform 3386 times the radius cubed bound. Three lower-order bounds and the exact Gram equation then imply the published normal-correction allowance.",
    bounds={"third_derivative_factor":3386,"normal_solution_radius":"59/50000",
            "certified_weighted_normal_limit":"21450745506647/375000000000000"})
retain("fourier-2346-cap1-weighted-jets-kernel.json",report)
print("Original seed 1 analytic Hadamard germ and the three actual weighted-jet theorems.")
