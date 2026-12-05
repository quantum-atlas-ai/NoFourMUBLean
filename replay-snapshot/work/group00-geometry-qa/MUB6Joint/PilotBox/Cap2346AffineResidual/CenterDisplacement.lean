import MUB6Joint.PilotBox.Cap2346Subdiv.Readback
import MUB6Joint.PilotBox.TangentMatrixBounds
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (Phase)
open MatchedPhaseError (flatten)
open NormalBasis (Cell)
open Cap2346Output (phaseData phaseScale)
open Cap2346Subdiv (targetRead storedPhase)
open TangentMatrixBounds (energy action)

private def numeratorAt (i : Fin 4) (p : Cell) : ℤ :=
  phaseData i ⟨6*p.1.val+p.2.val, by omega⟩

private theorem phase_mass :
    (∑ i : Fin 4, ∑ p : Cell, (numeratorAt i p)^2) ≤ (1913 : ℤ)^2 * phaseScale^2 := by
  decide +kernel

/-- The actual output map of the 2346 to 2711 transfer has the certified Euclidean bound. -/
theorem phase_read_bound (q : Phase) : ‖targetRead q‖ ≤ (1913 : ℝ) * ‖flatten q‖ := by
  let A : Matrix (Fin 4) Cell ℝ :=
    Matrix.of fun i p => (numeratorAt i p : ℝ) / (phaseScale : ℝ)
  have denominator_pos : 0 < (phaseScale : ℝ) := by norm_num [phaseScale]
  have bound : energy A ≤ (1913 : ℝ)^2 := by
    unfold energy
    simp only [A, Matrix.of_apply, div_pow, ← Finset.sum_div, ← Int.cast_pow, ← Int.cast_sum]
    apply (div_le_iff₀ (sq_pos_of_pos denominator_pos)).mpr
    exact_mod_cast phase_mass
  exact action A 1913 (by norm_num) bound (flatten q)

/-- The tighter horizontal center bound fits the target-coordinate center allowance. -/
theorem center_bound (center : Phase)
    (close : ‖flatten (center - storedPhase)‖ ≤ (1/480000 : ℝ)) :
    ‖targetRead (center - storedPhase)‖ ≤ (1913/480000 : ℝ) := by
  exact (phase_read_bound _).trans (by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left close (by norm_num : 0 ≤ (1913 : ℝ)))

#print axioms center_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``center_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
