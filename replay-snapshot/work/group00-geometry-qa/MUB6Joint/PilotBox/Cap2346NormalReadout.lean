import MUB6Joint.PilotBox.Cap2346Output
import MUB6Joint.PilotBox.TangentMatrixBounds
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346NormalReadout
open Matrix
open Cap2346Output (normalData phaseScale normal_output)
open CornerOutputMatrix (action real_matrix)
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (xscale)

private def denominator : ℤ := phaseScale * xscale

private theorem mass :
    (∑ i : Fin 4, ∑ j : Fin 21, (normalData i j)^2) ≤ (1563 : ℤ)^2 * denominator^2 := by
  decide +kernel

/-- The exact normalized target readout has operator norm at most 1563 on the frozen normal coordinates. -/
theorem norm_le (v : EuclideanSpace ℝ (Fin 21)) :
    ‖action normal_output v‖ ≤ (1563 : ℝ) * ‖v‖ := by
  have positive : (0 : ℝ) < denominator := by
    exact_mod_cast (show 0 < denominator by decide +kernel)
  have bound : TangentMatrixBounds.energy normal_output ≤ (1563 : ℝ)^2 := by
    change TangentMatrixBounds.energy (real_matrix normalData denominator) ≤ _
    unfold TangentMatrixBounds.energy
    simp only [real_matrix, Matrix.of_apply, div_pow, ← Finset.sum_div, ← Int.cast_pow, ← Int.cast_sum]
    rw [Int.cast_pow]
    apply (div_le_iff₀ (sq_pos_of_pos positive)).mpr
    exact_mod_cast mass
  exact TangentMatrixBounds.action normal_output 1563 (by norm_num) bound v

#print axioms norm_le
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_le do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346NormalReadout
