import MUB6Joint.Mixed.FourPlacedTransfer
import MUB6Joint.Mixed.Group00FromCheckedRoots
import MUB6Joint.Mixed.ChartRows.Group07
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierTube.Group07
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube.Group07Placed
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.StageC NoFourMUBs.KernelAtlas
open NoFourMUBs.KernelAtlas.X.SC175
open QatlibOpenQuestions.MUB6
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The checked tangent fit at each original index of Group07. -/
private def fit : Fin 4 → FourierTube.Fit :=
  ![FourierTube.Group07.fit2702, FourierTube.Group07.fit2703,
    FourierTube.Group07.fit2706, FourierTube.Group07.fit2708]

/-- Each full affine enclosure of Group07 is equivalent to an admissible phase at the released SC175 radii. -/
theorem placed (i : Fin 4) : Placed (Group07.records.get i).2.val := by
  apply placed_of_fit _ (fit i) (Group07.records.get i).2.property
  fin_cases i
  · exact FourierTube.Group07.valid2702
  · exact FourierTube.Group07.valid2703
  · exact FourierTube.Group07.valid2706
  · exact FourierTube.Group07.valid2708

/-- The four original Group07 enclosures inherit the physical SC175 exclusion from its published roots. -/
theorem excludes (roots : RootChecks) (i : Fin 4) :
    let s := (Group07.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ s.radius →
      frob (Q-center s-tang (dirs s) w-wind N) ≤ s.normal → ¬ QuartetEdge (phaseMat Q) :=
  exclude_placed (UpperPairs.quartet_of_cover AuditCover.parameter_check
    (AuditCover.covered_at_bars roots)) _ (placed i)

/-- The checked exclusion is on the exact entry used by each of the four original charts. -/
theorem chart_excludes (roots : RootChecks) (i : Fin 4) :
    (MUB6Joint.MixedFourier.ChartRows.Group07.rows.get i).AffineExclusion := by
  have entry : (MUB6Joint.MixedFourier.ChartRows.Group07.rows.get i).entry = Group07.records.get i := by
    fin_cases i <;> rfl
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

end MUB6Joint.MixedFourier.SourceTube.Group07Placed
