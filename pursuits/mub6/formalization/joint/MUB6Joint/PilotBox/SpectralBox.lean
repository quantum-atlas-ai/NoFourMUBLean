import MUB6Joint.PilotBox.SpectralFactor
import MUB6Joint.PilotBox.TangentMatrixBounds

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.SpectralBox
open Matrix SpectralFactor TangentMatrixBounds

/-- Perturb a certified midpoint operator by a matrix in its entrywise rational enclosure. -/
theorem operator_le {n : ℕ} (a : Matrix (Fin 21) (Fin n) ℝ)
    (m : Matrix (Fin 21) (Fin n) ℤ) (f : Matrix (Fin 21) (Fin 21) ℤ)
    (width : Matrix (Fin 21) (Fin n) ℤ)
    (scale widthScale center : ℤ) (allowance : ℕ) (positive : 0 < scale)
    (widthPositive : 0 < widthScale) (cap dev : ℚ) (capNonneg : 0 ≤ cap)
    (devNonneg : 0 ≤ dev)
    (entry : ∀ i j, Int.natAbs (defect m f center i j) ≤ allowance)
    (margin : ((center : ℚ) / (scale : ℚ))^2 + 21 * ((allowance : ℚ) / (scale : ℚ)^2) ≤ cap^2)
    (inBox : ∀ i j, |a i j - scaled scale m i j| ≤ (width i j : ℝ) / (widthScale : ℝ))
    (widthMass : ((∑ i, ∑ j, (width i j)^2 : ℤ) : ℚ) / (widthScale : ℚ)^2 ≤ dev^2)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin a x‖ ≤ ((cap : ℝ) + (dev : ℝ)) * ‖x‖ := by
  let mid := scaled scale m
  let e := a - mid
  have row (i j) : |e i j| ≤ (width i j : ℝ) / (widthScale : ℝ) := inBox i j
  have frob := energy_le e width widthScale widthPositive row
  have mass : (((∑ i, ∑ j, (width i j)^2 : ℤ) : ℝ) / (widthScale : ℝ)^2) ≤ (dev : ℝ)^2 := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_intCast] using (Rat.cast_le (K := ℝ)).mpr widthMass
  have small := action e (dev : ℝ) (by exact_mod_cast devNonneg) (frob.trans mass) x
  have middle : ‖Matrix.toEuclideanLin mid x‖ ≤ (cap : ℝ) * ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    change Real.sqrt (∑ i, ((scaled scale m *ᵥ fun k => x k) i)^2) ≤ _
    exact certified_norm m f scale center allowance positive cap capNonneg entry margin (fun k => x k)
  have split : Matrix.toEuclideanLin a x = Matrix.toEuclideanLin mid x + Matrix.toEuclideanLin e x := by
    apply PiLp.ext
    intro i
    change (a *ᵥ (fun k => x k)) i = (mid *ᵥ (fun k => x k)) i + (e *ᵥ (fun k => x k)) i
    rw [show a = mid + e by simp [e], Matrix.add_mulVec]
    rfl
  rw [split, add_mul]
  exact (norm_add_le _ _).trans (add_le_add middle small)

#print axioms operator_le
run_cmd do
  for ax in ← Lean.collectAxioms ``operator_le do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SpectralBox
