"""Compile every original same-corner cap at the first two published seed spheres."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

from continue_proofs_dec03 import build, t

repo=t.parent/"mub6-fourier-sc175-20261204"
project=t/"oq-mub6-70cd56c9"
tree=repo/"pursuits/mub6/experiments"
sys.path.insert(0,str(tree))
from atlas_affine_transfers import read_atlas
from check_seed_atlas_cap_rows import ATLAS
from export_atlas_transfer_shard import check_partition, make_shard
oq=Path("QatlibOpenQuestions/OpenQuestions/MUB6")
base=project/oq
library=".".join(oq.parts)
name="InitialT0Caps"
work=base/name
work.mkdir(exist_ok=True)
records=t/"first-two-released-T0-caps"
records.mkdir(exist_ok=True)
atlas=read_atlas(ATLAS)

def put(p, body):
    data=body.encode()
    if p.is_file():
        assert p.read_bytes()==data,p
    else:
        p.write_bytes(data)

bridge=(t/"PhysicalAffineCap.lean").read_text()
namespace="QatlibOpenQuestions.MUB6.SeedAtlas.InitialT0Caps"
bridge=bridge.replace("MUB6Joint.MixedFourier.AffineCaps",namespace)
bridge=bridge.replace("import QatlibOpenQuestions.", "public import QatlibOpenQuestions.")
bridge=bridge.replace("set_option autoImplicit", "/-! Bind the exact homogeneous cap to the original boundary test.\noq_supports: mub6\n-/\n\n@[expose] public section\n\nset_option autoImplicit")
put(work/"Bridge.lean","module\n\n"+bridge)
subprocess.run([sys.executable,"-B",tree/"export_seed_atlas_polar_shards.py",
                base/"PolarAtlasBatch","--start","0","--stop","2"],
               cwd=repo,check=True,capture_output=True, text=True)
manifests=[]
for i in (0,1):
    p=work/(f"Affine{i}.lean")
    manifest=records/f"Affine{i}.json"
    make_shard(atlas,i,i+1,p,manifest)
    manifests.append(manifest)
    entries=json.loads(manifest.read_text())["entries"]
    capref=f"Polar.Generated.Seed{i:04}.caps"
    items=[]
    for src,j,g,dst,wind in entries:
        assert i==src
        decl=f"Shard{src}to{src+1}.row{src}cap{j}"
        items.append(f"⟨({decl}, {capref} {j}), {decl}_valid, by unfold NamesCap; decide +kernel⟩")
    assert items
    imports=[f"{library}.{name}.Bridge",f"{library}.{name}.Affine{i}",
             f"{library}.PolarAtlasBatch.Seed{i:04}.Tables"]
    prefix=f"{namespace}.Seed{i}"
    body=f"""module

{chr(10).join(f'public import {dep}' for dep in imports)}
import Lean.Util.CollectAxioms

/-! Every original same-corner cap of the seed at index {i}.
oq_supports: mub6
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

namespace {prefix}
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer
open QatlibOpenQuestions.MUB6.SeedAtlas

/-- Each released T0 transfer uses its actual source cap from the polar data. -/
noncomputable def transfers : Fin {len(items)} → {{pair : ChartedEntry × Cap //
      pair.1.Valid ∧ NamesCap pair.1 pair.2}} :=
  ![{(','+chr(10)+'    ').join(items)}]

/-- Every original boundary point that hits one of these caps enters its exact target chart. -/
theorem inside (i : Fin {len(items)}) {{w : Fin 4 → ℝ}}
    (sphere : Real.sqrt (∑ j, w j ^ 2) = ((transfers i).val.1.sourceChart.radius : ℝ))
    (hit : (transfers i).val.2.Hits ((transfers i).val.1.sourceChart.radius : ℝ) w) :
    ∃ u : Fin 4 → ℝ,
      Real.sqrt (∑ j, u j ^ 2) < ((transfers i).val.1.targetChart.radius : ℝ) ∧
      ∀ j, ((transfers i).val.1.targetChart.center j : ℝ) +
          (∑ k, ((transfers i).val.1.targetChart.frame j k : ℝ) * u k) =
        ((transfers i).val.1.sourceChart.center j : ℝ) +
          (∑ k, ((transfers i).val.1.sourceChart.frame j k : ℝ) * w k) +
        2 * Real.pi * ((transfers i).val.1.winding j : ℝ) :=
  physical_interior (transfers i).property.1 (transfers i).property.2 sphere hit

#print axioms inside
run_cmd do
  for ax in ← Lean.collectAxioms ``inside do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end {prefix}
"""
    put(work/f"Seed{i}.lean",body)
check_partition(atlas,manifests,0,2,work)
build("seed1-prove-all-published-same-corner-caps-in-the-original-angle-chart",
      project,[f"{library}.{name}.Seed1"],6)
build("seed0-prove-all-published-same-corner-caps-in-the-original-angle-chart",
      project,[f"{library}.{name}.Seed0"],6)
