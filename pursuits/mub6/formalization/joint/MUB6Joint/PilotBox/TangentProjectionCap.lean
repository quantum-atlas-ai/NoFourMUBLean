import MUB6Joint.PilotBox.TangentMatrixBounds
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TangentProjectionCap
open Matrix TangentArithmetic
open TangentMatrixBounds (energy_le action)

/-- A checked integer Frobenius cap controls the physical left-inverse action. -/
theorem norm_le (b : Inverse) (limit : Nat)
    (mass : (∑ i : Fin 21, inverseRow b i) ≤ (limit : Int)^2 * inverseScale^2)
    (x : EuclideanSpace ℝ (Fin 30)) :
    ‖Matrix.toEuclideanLin (TangentDefect.leftMatrix b) x‖ ≤ (limit : ℝ) * ‖x‖ := by
  let a := TangentDefect.leftMatrix b
  let magnitudes : Matrix (Fin 21) (Fin 30) ℤ := Matrix.of fun i j => absInt (b i j)
  have pos : (0 : ℝ) < inverseScale := by norm_num [inverseScale]
  have exact_entry (i j) : |a i j| ≤ (magnitudes i j : ℝ) / (inverseScale : ℝ) := by
    simp only [a, magnitudes, Matrix.of_apply, TangentDefect.leftMatrix, abs_div, abs_of_pos pos,
      TangentIntervals.cast_absInt, le_refl]
  have e := energy_le a magnitudes inverseScale (by norm_num [inverseScale]) exact_entry
  apply action a (limit : ℝ) (Nat.cast_nonneg limit) _ x
  refine e.trans ?_
  simp only [magnitudes, Matrix.of_apply, Int.cast_sum, Int.cast_pow, TangentIntervals.cast_absInt, sq_abs]
  apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
  exact_mod_cast mass

#print axioms norm_le
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_le do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TangentProjectionCap
