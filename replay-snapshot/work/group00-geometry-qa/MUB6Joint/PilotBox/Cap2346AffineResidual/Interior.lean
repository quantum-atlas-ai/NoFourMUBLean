import MUB6Joint.PilotBox.FirstOriginalCorner2346
import MUB6Joint.PilotBox.Cap2346AffineResidual.AffinePrediction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)
open QatlibOpenQuestions.OpenQuestions.MUB6.Group00CornerBounds.Seed2346.Cap001.Target

/-- The checked difference from the released affine predictor, the displacement
of the actual center, and the weighted normal correction fit the original target. -/
theorem target_inside {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (sphere : ∑ i, (w i)^2 = r^2) (hit : (caps 1).Hits r w)
    (actual quadratic gap : Output)
    (predictor_residual : (∑ j, ((quadratic - affine r w) j)^2) ≤ (3/50 : ℝ)^2)
    (center_gap : ‖gap‖ ≤ (1913/480000 : ℝ))
    (physical_normal : ‖actual - quadratic - gap‖ ≤ (21450745506647/375000000000000 : ℝ)) :
    ∑ j, (actual j)^2 < 1 := by
  have quadratic_bound : ‖quadratic - affine r w‖ ≤ (3/50 : ℝ) := by
    rw [← EuclideanSpace.real_norm_sq_eq] at predictor_residual
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by simpa only [pow_two] using predictor_residual)
  have cap_bound : ‖actual - affine r w‖ < (budget : ℝ) := by
    have partition : actual - affine r w =
        ((actual - quadratic - gap) + gap) + (quadratic - affine r w) := by abel
    rw [partition]
    calc
      _ ≤ (‖actual - quadratic - gap‖ + ‖gap‖) + ‖quadratic - affine r w‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ((21450745506647/375000000000000 : ℝ) + 1913/480000) + 3/50 :=
        add_le_add (add_le_add physical_normal center_gap) quadratic_bound
      _ < (budget : ℝ) := by norm_num [budget]
  apply FirstOriginalCorner2346.target_inside hr sphere hit (fun j => actual j)
  have value := pow_lt_pow_left₀ cap_bound (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [EuclideanSpace.real_norm_sq_eq] at value
  exact value

#print axioms target_inside
run_cmd do
  for ax in ← Lean.collectAxioms ``target_inside do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
