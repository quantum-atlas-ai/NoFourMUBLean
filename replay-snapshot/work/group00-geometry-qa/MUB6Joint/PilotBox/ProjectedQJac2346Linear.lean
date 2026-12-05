import MUB6Joint.PilotBox.SpectralBox
import MUB6Joint.PilotBox.ProjectedQJac2346LinearKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.ProjectedQJac2346Linear
open SpectralFactor SpectralBox Matrix

/-- Common scale of the integer midpoint, complement factor, and Gram target. -/
abbrev scale : ℤ := ProjectedQJac2346LinearKernel.scale

/-- Scale of the exact outward radii of the tensor entries. -/
abbrev widthScale : ℤ := ProjectedQJac2346LinearKernel.widthScale

/-- Common diagonal target of the Gram complement. -/
abbrev center : ℤ := ProjectedQJac2346LinearKernel.center

/-- Certified entrywise allowance for the integer Gram defect. -/
abbrev allowance : ℕ := ProjectedQJac2346LinearKernel.allowance




/-- Rows of the certified integer midpoint matrix, in the original tensor order. -/
def midpoint : Matrix (Fin 21) (Fin 336) ℤ :=
  Matrix.of fun i j => ProjectedQJac2346LinearKernel.entry ProjectedQJac2346LinearKernel.midpointData i j




/-- Rows of the certified integer complement matrix, in the original tensor order. -/
def complement : Matrix (Fin 21) (Fin 21) ℤ :=
  Matrix.of fun i j => ProjectedQJac2346LinearKernel.entry ProjectedQJac2346LinearKernel.complementData i j




/-- Rows of the certified integer width matrix, in the original tensor order. -/
def width : Matrix (Fin 21) (Fin 336) ℤ :=
  Matrix.of fun i j => ProjectedQJac2346LinearKernel.entry ProjectedQJac2346LinearKernel.widthData i j

/-- Every entry of the integer Gram defect lies within the stated allowance. -/
theorem defect_le : ∀ i j : Fin 21, (defect midpoint complement center i j).natAbs ≤ allowance := by
  intro i j
  have agree : ProjectedQJac2346LinearKernel.defect i j = defect midpoint complement center i j := by
    simp only [ProjectedQJac2346LinearKernel.defect, defect, List.sum_ofFn, midpoint, complement, Matrix.of_apply]
  rw [← agree]
  fin_cases i
  · exact ProjectedQJac2346LinearKernel.row00 j
  · exact ProjectedQJac2346LinearKernel.row01 j
  · exact ProjectedQJac2346LinearKernel.row02 j
  · exact ProjectedQJac2346LinearKernel.row03 j
  · exact ProjectedQJac2346LinearKernel.row04 j
  · exact ProjectedQJac2346LinearKernel.row05 j
  · exact ProjectedQJac2346LinearKernel.row06 j
  · exact ProjectedQJac2346LinearKernel.row07 j
  · exact ProjectedQJac2346LinearKernel.row08 j
  · exact ProjectedQJac2346LinearKernel.row09 j
  · exact ProjectedQJac2346LinearKernel.row10 j
  · exact ProjectedQJac2346LinearKernel.row11 j
  · exact ProjectedQJac2346LinearKernel.row12 j
  · exact ProjectedQJac2346LinearKernel.row13 j
  · exact ProjectedQJac2346LinearKernel.row14 j
  · exact ProjectedQJac2346LinearKernel.row15 j
  · exact ProjectedQJac2346LinearKernel.row16 j
  · exact ProjectedQJac2346LinearKernel.row17 j
  · exact ProjectedQJac2346LinearKernel.row18 j
  · exact ProjectedQJac2346LinearKernel.row19 j
  · exact ProjectedQJac2346LinearKernel.row20 j

/-- Compare the rational midpoint, defect allowance, and spectral cap. -/
theorem margin_le : ((center : ℚ) / (scale : ℚ))^2 +
    21 * ((allowance : ℚ) / (scale : ℚ)^2) ≤ (13408849 / 65536)^2 := by
  decide +kernel

/-- Sum the exact squared entry bounds for the perturbation. -/
theorem mass_le : ((∑ i, ∑ j, (width i j)^2 : ℤ) : ℚ) / (widthScale : ℚ)^2 ≤ (3 / 65536)^2 := by
  let total : ℤ := ∑ i, ∑ j, (width i j)^2
  have agree : ProjectedQJac2346LinearKernel.mass = total := by
    simp only [ProjectedQJac2346LinearKernel.mass, total, List.sum_ofFn, width, Matrix.of_apply]
  have checked : total * (65536 : ℤ)^2 ≤ (widthScale * 3)^2 := by
    simpa only [agree] using ProjectedQJac2346LinearKernel.mass_checked
  have rational : (total : ℚ) * (65536 : ℚ)^2 ≤ ((widthScale : ℚ) * 3)^2 := by
    exact_mod_cast checked
  have positive : (0 : ℚ) < widthScale := by
    exact_mod_cast (show (0 : ℤ) < widthScale by decide +kernel)
  change (total : ℚ) / (widthScale : ℚ)^2 ≤ (3 / 65536)^2
  apply (div_le_iff₀ (sq_pos_of_pos positive)).mpr
  calc
    (total : ℚ) ≤ ((widthScale : ℚ) * 3)^2 / (65536 : ℚ)^2 :=
      (le_div_iff₀ (by norm_num)).mpr rational
    _ = (3 / 65536)^2 * (widthScale : ℚ)^2 := by ring

/-- Every real matrix in this integer box has the certified operator norm. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin 336) ℝ)
    (inBox : ∀ i j, |a i j - scaled scale midpoint i j| ≤ (width i j : ℝ) / (widthScale : ℝ))
    (x : EuclideanSpace ℝ (Fin 336)) :
    ‖Matrix.toEuclideanLin a x‖ ≤ ((13408849 / 65536) + (3 / 65536) : ℝ) * ‖x‖ := by
  have h := operator_le a midpoint complement width scale widthScale center allowance
    (by decide +kernel) (by decide +kernel) (13408849 / 65536) (3 / 65536)
    (by decide +kernel) (by decide +kernel) defect_le margin_le inBox mass_le x
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using h

#print axioms operator_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``operator_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.ProjectedQJac2346Linear
