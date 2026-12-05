"""Retain the current-lock result for the exact complete-basis formulation."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

from continue_proofs_dec03 import t

branch=t.parent/"mub6-fourier-sc175-20261204"
project=t/"oq-mub6-70cd56c9"
basis=Path("QatlibOpenQuestions/OpenQuestions/MUB6/CompleteAtlasMaximum")
job="mub6-70cd-audit-complete-basis-equivalence"
name="QatlibDev.OpenQuestions.MUB6.greatest_complete_iff_no_atlas_quartet"
def digest(p):return sha256(p.read_bytes()).hexdigest()
log=t/(job+".log")
mark=t/(job+".exit")
assert mark.stat().st_mtime_ns>=log.stat().st_mtime_ns and mark.read_text().strip()=="0"
assert "IsGreatest {k | ∃ b, BasisMUBFamily b} 3 ↔ ¬AdmitsMatrixFamily" in log.read_text()
m=re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]",log.read_text())
assert m is not None
axs=[a.strip() for a in m[1].split(",")]
assert set(axs)=={"propext","Classical.choice","Quot.sound"}
trace=json.loads((project/".lake/build/lib/lean"/basis.with_suffix('.trace')).read_bytes())
cache=Path.home()/".elan/toolchains/leanprover--lean4---v4.35.0/lake/cache/artifacts"/trace["outputs"]["o"][0]
provider=project/basis.with_suffix(".lean")
assert digest(provider)==digest(branch/basis.with_suffix(".lean"))
assert digest(project/"lake-manifest.json")==digest(branch/"lake-manifest.json")
pin,=[entry["rev"] for entry in json.loads((project/"lake-manifest.json").read_bytes())["packages"] if entry["name"]=="Qatlib"]
assert subprocess.check_output(["git","-C",project/".lake/packages/Qatlib","rev-parse","HEAD"],text=True).strip()==pin
receipt={"theorem":name,"scope":"Equivalence between the greatest complete-basis count being three and exclusion of a four-matrix family.",
         "qatlib_revision":pin,"lean_toolchain":(project/"lean-toolchain").read_text().strip(),"axioms":axs,
         "source_sha256":digest(provider),"olean_sha256":digest(cache),"restored_from_lake_cache":trace["synthetic"],
         "audit_source_sha256":digest(project/".lake/ReadbackMub6CompleteAtlas.lean")}
(branch/"pursuits/mub6/notes/complete-basis-equivalence-70cd56c9.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(receipt["theorem"])
