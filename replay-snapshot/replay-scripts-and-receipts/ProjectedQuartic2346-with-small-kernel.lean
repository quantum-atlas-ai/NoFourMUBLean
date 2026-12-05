import MUB6Joint.PilotBox.SpectralBox
import MUB6Joint.PilotBox.ProjectedQuartic2346SmallKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.ProjectedQuartic2346
open SpectralFactor SpectralBox Matrix

/-- Common scale of the integer midpoint, complement factor, and Gram target. -/
abbrev scale : ℤ := ProjectedQuartic2346SmallKernel.scale

/-- Scale of the exact outward radii of the tensor entries. -/
abbrev widthScale : ℤ := ProjectedQuartic2346SmallKernel.widthScale

/-- Common diagonal target of the Gram complement. -/
abbrev center : ℤ := ProjectedQuartic2346SmallKernel.center

/-- Certified entrywise allowance for the integer Gram defect. -/
abbrev allowance : ℕ := ProjectedQuartic2346SmallKernel.allowance




/-- Rows of the certified integer midpoint matrix, in the original tensor order. -/
def midpoint : Matrix (Fin 21) (Fin 256) ℤ :=
  Matrix.of fun i j => ProjectedQuartic2346SmallKernel.entry ProjectedQuartic2346SmallKernel.midpointData i j




/-- Rows of the certified integer complement matrix, in the original tensor order. -/
def complement : Matrix (Fin 21) (Fin 21) ℤ :=
  Matrix.of fun i j => ProjectedQuartic2346SmallKernel.entry ProjectedQuartic2346SmallKernel.complementData i j




/-- Rows of the certified integer width matrix, in the original tensor order. -/
def width : Matrix (Fin 21) (Fin 256) ℤ :=
  Matrix.of fun i j => ProjectedQuartic2346SmallKernel.entry ProjectedQuartic2346SmallKernel.widthData i j

/-- Every entry of the integer Gram defect lies within the stated allowance. -/
theorem defect_le : ∀ i j : Fin 21, (defect midpoint complement center i j).natAbs ≤ allowance := by
  intro i j
  have agree : ProjectedQuartic2346SmallKernel.defect i j = defect midpoint complement center i j := by
    simp only [ProjectedQuartic2346SmallKernel.defect, defect, List.sum_ofFn, midpoint, complement, Matrix.of_apply]
  rw [← agree]
  fin_cases i
  · exact ProjectedQuartic2346SmallKernel.row00 j
  · exact ProjectedQuartic2346SmallKernel.row01 j
  · exact ProjectedQuartic2346SmallKernel.row02 j
  · exact ProjectedQuartic2346SmallKernel.row03 j
  · exact ProjectedQuartic2346SmallKernel.row04 j
  · exact ProjectedQuartic2346SmallKernel.row05 j
  · exact ProjectedQuartic2346SmallKernel.row06 j
  · exact ProjectedQuartic2346SmallKernel.row07 j
  · exact ProjectedQuartic2346SmallKernel.row08 j
  · exact ProjectedQuartic2346SmallKernel.row09 j
  · exact ProjectedQuartic2346SmallKernel.row10 j
  · exact ProjectedQuartic2346SmallKernel.row11 j
  · exact ProjectedQuartic2346SmallKernel.row12 j
  · exact ProjectedQuartic2346SmallKernel.row13 j
  · exact ProjectedQuartic2346SmallKernel.row14 j
  · exact ProjectedQuartic2346SmallKernel.row15 j
  · exact ProjectedQuartic2346SmallKernel.row16 j
  · exact ProjectedQuartic2346SmallKernel.row17 j
  · exact ProjectedQuartic2346SmallKernel.row18 j
  · exact ProjectedQuartic2346SmallKernel.row19 j
  · exact ProjectedQuartic2346SmallKernel.row20 j

/-- Compare the rational midpoint, defect allowance, and spectral cap. -/
theorem margin_le : ((center : ℚ) / (scale : ℚ))^2 +
    21 * ((allowance : ℚ) / (scale : ℚ)^2) ≤ (19987943 / 65536)^2 := by
  decide +kernel

/-- Sum the exact squared entry bounds for the perturbation. -/
theorem mass_le : ((∑ i, ∑ j, (width i j)^2 : ℤ) : ℚ) / (widthScale : ℚ)^2 ≤ (39 / 65536)^2 := by
  let total : ℤ := ∑ i, ∑ j, (width i j)^2
  have agree : ProjectedQuartic2346SmallKernel.mass = total := by
    simp only [ProjectedQuartic2346SmallKernel.mass, total, List.sum_ofFn, width, Matrix.of_apply]
  have checked : total * (65536 : ℤ)^2 ≤ (widthScale * 39)^2 := by
    simpa only [agree] using ProjectedQuartic2346SmallKernel.mass_checked
  have rational : (total : ℚ) * (65536 : ℚ)^2 ≤ ((widthScale : ℚ) * 39)^2 := by
    exact_mod_cast checked
  have positive : (0 : ℚ) < widthScale := by
    exact_mod_cast (show (0 : ℤ) < widthScale by decide +kernel)
  change (total : ℚ) / (widthScale : ℚ)^2 ≤ (39 / 65536)^2
  apply (div_le_iff₀ (sq_pos_of_pos positive)).mpr
  calc
    (total : ℚ) ≤ ((widthScale : ℚ) * 39)^2 / (65536 : ℚ)^2 :=
      (le_div_iff₀ (by norm_num)).mpr rational
    _ = (39 / 65536)^2 * (widthScale : ℚ)^2 := by ring

/-- Every real matrix in this integer box has the certified operator norm. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin 256) ℝ)
    (inBox : ∀ i j, |a i j - scaled scale midpoint i j| ≤ (width i j : ℝ) / (widthScale : ℝ))
    (x : EuclideanSpace ℝ (Fin 256)) :
    ‖Matrix.toEuclideanLin a x‖ ≤ ((19987943 / 65536) + (39 / 65536) : ℝ) * ‖x‖ := by
  have h := operator_le a midpoint complement width scale widthScale center allowance
    (by decide +kernel) (by decide +kernel) (19987943 / 65536) (39 / 65536)
    (by decide +kernel) (by decide +kernel) defect_le margin_le inBox mass_le x
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using h

#print axioms operator_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``operator_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.ProjectedQuartic2346
