"""Recover all 97 Fourier center records, retaining exact provenance and the physical completion."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

from continue_proofs_dec03 import t,build

branch=t.parent/"mub6-fourier-sc175-20261204"
project=t/"oq-mub6-70cd56c9"
repo_path=Path("QatlibOpenQuestions/OpenQuestions/MUB6")
folder=project/repo_path
module_root=".".join(repo_path.parts)
notes=branch/"pursuits/mub6/notes"
package=t.parent/"mub6-atlas-20261201/pursuits/mub6/notes/phase-atlas-all-center-witnesses.jsonl.gz"
sys.path.insert(0,str(branch/"pursuits/mub6/experiments"))
from export_atlas_center_records import packed_records,module
from export_fourier_wholeball_scalar_rows import published_indices
from check_seed_atlas_cap_rows import ATLAS,decode_dyadic
from atlas_affine_transfers import read_atlas
from capture_atlas_center_sides import rational

def read_gzip(p):
    return json.loads(gzip.decompress(p.read_bytes()))

def put(p,data):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.is_file():
        assert p.read_bytes()==data,p
    else:
        p.write_bytes(data)

ids=published_indices()
keep=set(ids)
chart=read_atlas(ATLAS)["seeds"]
inventory=read_gzip(notes/"phase-atlas-all-center-lean-inputs.json.gz")
archive_manifest=notes/"phase-atlas-all-center-witnesses-manifest.json.gz"
original=read_gzip(archive_manifest)
assert original["bundle_sha256"]==inventory["bundle_sha256"]
manifest={}

def name(i):
    return f"Record{i:04}"

for record,digest in packed_records(package,archive_manifest):
    i=record["seed_index"]
    if i not in keep:
        continue
    assert record["source_orientation"]==chart[i]["o"]==1
    sides={s["side"]:s for s in record["sides"]}
    chart_theta=list(map(decode_dyadic,chart[i]["theta0"]))
    assert list(map(rational,sides["horizontal"]["theta"]))==chart_theta
    assert list(map(rational,sides["vertical"]["theta"]))==[chart_theta[k] for k in (0,2,1,3)]
    lean=module(record,digest).encode()
    exact_sha=sha256(lean).hexdigest()
    assert inventory["records"][i]==[i,len(lean),exact_sha]
    put(folder/"CenterAtlasBatch"/f"{name(i)}.lean",lean)
    manifest[i]={"published_witness_sha256":digest,"lean_sha256":exact_sha}
assert list(manifest)==ids
(t/"all-97-original-fourier-center-inputs-dec05.json").write_text(json.dumps(manifest,indent=2)+"\n")
prefix=f"{module_root}.FourierPhysicalCenters"
from itertools import islice
for start in range(0,len(ids),4):
    number=start//4
    group=ids[start:start+4]
    suffix=f"Group{number:02}"
    stem=f"QatlibOpenQuestions.MUB6.SeedAtlas.FourierCenters.{suffix}"
    lines=["module","",f"public import {module_root}.FourierPilotPhysicalCenters",
           *[f"public import {module_root}.CenterAtlasBatch.{name(i)}" for i in group],
           "import Mathlib.Tactic.FinCases","import Lean.Util.CollectAxioms","",
           "/-! Physical completions of the original Fourier seed charts.", "oq_supports: mub6","-/","",
           "@[expose] public section", "", "set_option warningAsError true", "set_option autoImplicit false",
           f"namespace {stem}", "open Matrix Metric",
           "open QatlibOpenQuestions.MUB6.SeedSide",
           "open Center Orientation SideGram Neighborhood FourierPilot", "",
           "private theorem at_center {a b : Side} {θ θ' : Fin 4 → ℚ} {c d : Fin 6 → ℚ}",
           "    (order : transposeSeed (rationalPoint θ) = rationalPoint θ')",
           "    (hr : ∃ h, h ∈ closedBall (rationalPoint c) a.ε ∧ equations (rationalPoint θ) h = 0 ∧",
           "      (B h).det ≠ 0 ∧ 0 < (signature (B h)).im)",
           "    (vr : ∃ v, v ∈ closedBall (rationalPoint d) b.ε ∧ equations (rationalPoint θ') v = 0 ∧",
           "      (B v).det ≠ 0 ∧ (signature (B v)).im < 0) : AtCenter a b θ c d := by",
           "  obtain ⟨h, hm, he, hd, hs⟩ := hr",
           "  obtain ⟨v, vm, ve, vd, vs⟩ := vr",
           "  rw [← order] at ve",
           "  exact ⟨h, v, hm, vm, he, ve, hs, vs, complete_roots he ve hd vd hs vs⟩",""]
    for i in group:
        lines.extend([f"open Trig.{name(i)} in",
                      f"/-- An exact physical Hadamard completion for published Fourier seed {i}. -/",
                      f"theorem center{i} : AtCenter horizontal vertical horizontalTheta horizontalCenter verticalCenter :=",
                      "  at_center (by funext k; fin_cases k <;> rfl)",
                      "    horizontal_oriented_root.exists vertical_oriented_root.exists",
                      "",f"#print axioms center{i}",""])
    declarations=", ".join(f"``center{i}" for i in group)
    lines.extend(["run_cmd do",f"  for thm in #[{declarations}] do",
                  "    for ax in ← Lean.collectAxioms thm do",
                  "      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
                  '        throwError "{thm} depends on {ax}"',"",f"end {stem}",""])
    put(folder/"FourierPhysicalCenters"/(suffix+".lean"),"\n".join(lines).encode())
print("Recovered and matched",len(ids),"original physical center inputs.",flush=True)
if "--check" in sys.argv:
    build("published-fourier-center-completions-01",project,[f"{prefix}.Group01"],6)
