"""Retain the checked real-radius consumer for seed 2346's first outgoing cap."""
from hashlib import sha256
import json
from pathlib import Path
import re

from continue_proofs_dec03 import t
base=t/"group00-geometry-qa"
notes=t.parent/"mub6-fourier-sc175-20261204/pursuits/mub6/notes"
name="MUB6Joint.PilotBox.Cap2346AffineResidual.Interior"
root=Path(*name.split("."))
theorem="MUB6Joint.PilotBox.Cap2346AffineResidual.target_inside"
job="group00-2346-original-cap-interior-from-affine-residual"
log=t/(job+".log")
mark=t/(job+".exit")
assert mark.read_text().strip()=="0" and mark.stat().st_mtime_ns>=log.stat().st_mtime_ns

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

src=base/root.with_suffix(".lean")
obj=base/".lake/build/lib/lean"/root.with_suffix(".olean")
trace=json.loads(obj.with_suffix(".trace").read_bytes())
assert not trace["synthetic"] and any(Path(p)==src for p,_ in trace["inputs"])
text=" ".join(m["message"] for m in trace["log"])
m=re.search(rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]",text)
assert m
axs=[a.strip() for a in m[1].split(",")]
assert set(axs)=={"propext","Classical.choice","Quot.sound"}
deps=json.loads((base/".lake/build/ir"/root.with_suffix(".setup.json")).read_bytes())["importArts"]
imports={}
for dep in ("MUB6Joint.PilotBox.FirstOriginalCorner2346","MUB6Joint.PilotBox.Cap2346AffineResidual.AffinePrediction"):
    artifact=Path(deps[dep][0][0])
    expected=base/".lake/build/lib/lean"/Path(*dep.split(".")).with_suffix(".trace")
    assert json.loads(expected.read_bytes())["outputs"]["o"][0]==artifact.name
    imports[dep]=digest(artifact)
pin,=[a["rev"] for a in json.loads((base/"lake-manifest.json").read_bytes())["packages"] if a["name"]=="mathlib"]
receipt={"source_seed":2346,"source_cap":1,"target_seed":2711,
         "scope":"At a positive source radius on the actual cap, the three individual norm budgets imply open unit-target membership.",
         "expected_hypothesis_bounds":{"predictor_error":"3/50","center_gap":"1913/480000","weighted_normal":"21450745506647/375000000000000"},
         "theorem":theorem,"axioms":axs,"mathlib_revision":pin,
         "lean_toolchain":(base/"lean-toolchain").read_text().strip(),"source_sha256":digest(src),
         "olean_sha256":digest(obj),"trace_sha256":digest(obj.with_suffix(".trace")),
         "actual_import_olean_sha256":imports}
(notes/"fourier-2346-cap1-interior-kernel.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(receipt["theorem"])
