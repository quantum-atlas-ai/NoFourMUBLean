import MUB6Joint.PilotBox.TangentMatrixBounds

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CenteredBoxNorm
open Matrix TangentArithmetic TangentIntervals TangentMatrixBounds

/-- Bound a real matrix operator by the squared upper endpoints of its centered integer box. -/
theorem norm_le {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ)
    (mid radius : Matrix (Fin m) (Fin n) ℤ) (scale : ℤ) (positive : 0 < scale)
    (cap : ℚ) (nonneg : 0 ≤ cap)
    (inBox : ∀ i j, |a i j-(mid i j : ℝ)/(scale : ℝ)| ≤ (radius i j : ℝ)/(scale : ℝ))
    (mass : ((∑ i, ∑ j, (absInt (mid i j)+radius i j)^2 : ℤ) : ℚ)/(scale : ℚ)^2 ≤ cap^2)
    (x : EuclideanSpace ℝ (Fin n)) : ‖Matrix.toEuclideanLin a x‖ ≤ (cap : ℝ)*‖x‖ := by
  let v : Matrix (Fin m) (Fin n) ℤ := Matrix.of (fun i j => absInt (mid i j)+radius i j)
  have scalePos : (0 : ℝ) < scale := by exact_mod_cast positive
  have absEntry (i j) : |a i j| ≤ (v i j:ℝ)/(scale:ℝ) := by
    have h := target_error (target := 0) (inBox i j)
    rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_div, abs_of_pos scalePos, ← add_div] at h
    simpa only [v, Matrix.of_apply, Int.cast_add, cast_absInt] using h
  have e := energy_le a v scale positive absEntry
  apply action a (cap:ℝ) (by exact_mod_cast nonneg) _ x
  refine e.trans ?_
  simpa only [v, Matrix.of_apply, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast] using
    (Rat.cast_le (K := ℝ)).mpr mass

#print axioms norm_le
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_le do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CenteredBoxNorm
