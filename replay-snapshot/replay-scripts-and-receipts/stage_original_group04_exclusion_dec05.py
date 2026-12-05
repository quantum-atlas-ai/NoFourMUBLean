"""Attach the four already checked Group04 fits to the actual SC175 root consumer."""
from pathlib import Path
import json
from hashlib import sha256

from continue_proofs_dec03 import build, t

project=t/"sc175-upper-four-source-joint-70cd56c9"
repo=t.parent/"mub6-fourier-sc175-20261204"
fit=Path("QatlibOpenQuestions/OpenQuestions/MUB6/FourierTube/Group04")
source=repo/fit.with_suffix(".lean")
name="MUB6Joint.Mixed.Group04FromCheckedRoots"
module=Path(*name.split("."))
ids=[2681,2683,2685,2687]
key="published-fourier-original-group04-uses-the-sc175-root-cover"

spec=json.loads((t/"mub6-current-97-after-original-roots/source-bindings.json").read_bytes())
assert spec["original_indices"][16:20]==ids
assert sha256(source.read_bytes()).hexdigest()==spec["sources"][str(fit.with_suffix(".lean"))]
trace=json.loads((repo/".lake/build/lib/lean"/fit.with_suffix(".trace")).read_bytes())
assert not trace["synthetic"] and any(a==str(source) for a,_ in trace["inputs"])
audit=" ".join(m["message"] for m in trace["log"])
for i in ids:
    assert f"Group04.valid{i}' depends on axioms: [propext, Classical.choice, Quot.sound]" in audit,i

lean = """import MUB6Joint.Mixed.FourPlacedTransfer
import MUB6Joint.Mixed.Group00FromCheckedRoots
import MUB6Joint.Mixed.ChartRows.Group04
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group04
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube.Group04Placed
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The checked tangent fit at each original index of Group04. -/
private def fit : Fin 4 → FourierTube.Fit :=
  ![FourierTube.Group04.fit2681, FourierTube.Group04.fit2683,
    FourierTube.Group04.fit2685, FourierTube.Group04.fit2687]

/-- Each full affine enclosure of Group04 is equivalent to an admissible phase at the released SC175 radii. -/
theorem placed (i : Fin 4) : Placed (Group04.records.get i).2.val := by
  apply placed_of_fit _ (fit i) (Group04.records.get i).2.property
  fin_cases i
  · exact FourierTube.Group04.valid2681
  · exact FourierTube.Group04.valid2683
  · exact FourierTube.Group04.valid2685
  · exact FourierTube.Group04.valid2687

/-- The four original Group04 enclosures inherit the physical SC175 exclusion from its published roots. -/
theorem excludes (roots : RootChecks) (i : Fin 4) :
    let s := (Group04.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ s.radius →
      frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal → ¬ QuartetEdge (phaseMat Q) :=
  exclude_placed (UpperPairs.quartet_of_cover AuditCover.parameter_check
    (AuditCover.covered_at_bars roots)) _ (placed i)

/-- The checked exclusion is on the exact entry used by each of the four original charts. -/
theorem chart_excludes (roots : RootChecks) (i : Fin 4) :
    (MUB6Joint.MixedFourier.ChartRows.Group04.rows.get i).AffineExclusion := by
  have entry : (MUB6Joint.MixedFourier.ChartRows.Group04.rows.get i).entry = Group04.records.get i := by
    rw [← MUB6Joint.MixedFourier.ChartRows.Group04.same_entries]
    rfl
  unfold SourceRow.AffineExclusion
  rw [entry]
  exact excludes roots i

#print axioms placed
#print axioms excludes
#print axioms chart_excludes
run_cmd do
  for name in #[``placed, ``excludes, ``chart_excludes] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube.Group04Placed
"""
target=project/module.with_suffix(".lean")
target.write_text(lean)
build(key, project, [name], 6)
