import MUB6Joint.PilotBox.CenteredBoxNorm
import MUB6Joint.PilotBox.CornerOutputMatrix
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.WeightedBox
open Matrix CornerOutputMatrix
open scoped BigOperators

/-- The width of the pushed-forward interval uses the absolute weights. -/
def widths {m k n : ℕ} (left : Matrix (Fin m) (Fin k) ℤ)
    (input : Matrix (Fin k) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  left.map abs * input

/-- Applying the exact output matrix transfers a centered integer enclosure
to the exact weighted midpoint and the summed absolute widths. -/
theorem encloses {m k n : ℕ} (left : Matrix (Fin m) (Fin k) ℤ) (a : Matrix (Fin k) (Fin n) ℝ)
    (mid rad : Matrix (Fin k) (Fin n) ℤ) (ls ds : ℤ) (lpos : 0 < ls)
    (membership : ∀ i j, |a i j - (mid i j : ℝ) / (ds : ℝ)| ≤ (rad i j : ℝ) / (ds : ℝ))
    (i : Fin m) (j : Fin n) :
    |(real_matrix left ls * a) i j - ((left * mid) i j : ℝ) / ((ls*ds : ℤ) : ℝ)| ≤
      (widths left rad i j : ℝ) / ((ls*ds : ℤ) : ℝ) := by
  let L := real_matrix left ls
  let M := real_matrix mid ds
  have dL : (0 : ℝ) < ls := by exact_mod_cast lpos
  have center : ((left * mid) i j : ℝ) / ((ls*ds : ℤ) : ℝ) = (L*M) i j := by
    rw [real_mul]
    rfl
  rw [center]
  change |(L*a) i j - (L*M) i j| ≤ _
  rw [← Matrix.sub_apply, ← Matrix.mul_sub, Matrix.mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have entry (o : Fin k) (_ : o ∈ (Finset.univ : Finset (Fin k))) :
      |L i o * (a - M) o j| ≤
        (((left i o).natAbs : ℝ) / (ls : ℝ)) * ((rad o j : ℝ) / (ds : ℝ)) := by
    rw [abs_mul]
    have value : |L i o| = ((left i o).natAbs : ℝ) / (ls : ℝ) := by
      simp only [L, real_matrix, Matrix.of_apply, abs_div, abs_of_pos dL,
        ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [value]
    exact mul_le_mul_of_nonneg_left (membership o j) (div_nonneg (Nat.cast_nonneg _) dL.le)
  refine (Finset.sum_le_sum entry).trans ?_
  apply le_of_eq
  simp only [widths, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro o _
  rw [← Int.natCast_natAbs, Int.cast_natCast]
  exact div_mul_div_comm _ _ _ _

/-- The weighted real tensor acts with its checked Frobenius budget. -/
theorem norm_le {m k n : ℕ} (left : Matrix (Fin m) (Fin k) ℤ) (a : Matrix (Fin k) (Fin n) ℝ)
    (mid rad : Matrix (Fin k) (Fin n) ℤ) (ls ds : ℤ) (lpos : 0 < ls) (dpos : 0 < ds)
    (membership : ∀ i j, |a i j - (mid i j : ℝ) / (ds : ℝ)| ≤ (rad i j : ℝ) / (ds : ℝ))
    (cap : ℚ) (cap0 : 0 ≤ cap)
    (mass : ((∑ i, ∑ j, (TangentArithmetic.absInt ((left*mid) i j)+widths left rad i j)^2 : ℤ) : ℚ) /
      ((ls*ds : ℤ) : ℚ)^2 ≤ cap^2)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(real_matrix left ls * a).toEuclideanLin x‖ ≤ (cap : ℝ) * ‖x‖ :=
  CenteredBoxNorm.norm_le _ _ _ _ (mul_pos lpos dpos) cap cap0
    (encloses left a mid rad ls ds lpos membership) mass x

#print axioms norm_le
run_cmd do
  for decl in [``encloses, ``norm_le] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.WeightedBox
