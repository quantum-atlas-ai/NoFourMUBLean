import MUB6Joint.PilotBox.Cap2346CubicCap.Data
import MUB6Joint.PilotBox.Cap2346CubicCap.Grouped
import MUB6Joint.PilotBox.Cap2346Output
import MUB6Joint.PilotBox.ProjectedCubic2346
import MUB6Joint.PilotBox.WeightedBox
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346CubicCap
open scoped BigOperators
open CapBoxRange
open Cap2346Output (normalData normal_output phaseScale)
open ProjectedCubic2346 (width widthScale scale)
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (xscale)

private def outputScale : ℤ := phaseScale * xscale
private def denom : ℤ := outputScale * scale
private def grid : ℤ := 4294967296

private def groupedMid (i : Fin 4) (k : Fin 20) : ℤ :=
  ∑ j ∈ columns k, (normalData * ProjectedCubic2346.midpoint) i j

private def groupedRad (i : Fin 4) (k : Fin 20) : ℤ :=
  ∑ j ∈ columns k, WeightedBox.widths normalData width i j

private theorem integer_bounds (i : Fin 4) (k : Fin 20) :
    (coefficients i k).lo * denom ≤ grid * (groupedMid i k - groupedRad i k) ∧
      grid * (groupedMid i k + groupedRad i k) ≤ (coefficients i k).hi * denom := by
  fin_cases i <;> fin_cases k <;> decide +kernel

/-- The rational certificate contains every grouped coefficient of the actual
weighted cubic tensor, with the source-directed rounding widths included. -/
theorem weighted_entries (A : Matrix (Fin 21) (Fin 64) ℝ)
    (hA : ∀ i j, |A i j - (ProjectedCubic2346.midpoint i j : ℝ) / (scale : ℝ)| ≤
      (width i j : ℝ) / (widthScale : ℝ)) (i : Fin 4) (k : Fin 20) :
    (coefficients i k).Mem
      ((4294967296 : ℝ) * ∑ j ∈ columns k, (normal_output * A) i j) := by
  have output_pos : 0 < outputScale := by decide +kernel
  have den_pos : (0 : ℝ) < (denom : ℝ) := by
    exact_mod_cast (show 0 < denom by decide +kernel)
  have hg : (0 : ℝ) ≤ (grid : ℝ) := by norm_num [grid]
  have coefficient (j : Fin 64) :=
    WeightedBox.encloses normalData A ProjectedCubic2346.midpoint width outputScale scale output_pos hA i j
  have den_eq : outputScale * scale = denom := rfl
  have lower (j : Fin 64) :
      (((normalData * ProjectedCubic2346.midpoint) i j : ℝ) - (WeightedBox.widths normalData width i j : ℝ)) /
        (denom : ℝ) ≤ (normal_output * A) i j := by
    have entry := (abs_le.mp (coefficient j)).1
    change -((WeightedBox.widths normalData width i j : ℝ) / ((outputScale * scale : ℤ) : ℝ)) ≤
      (normal_output * A) i j - ((normalData * ProjectedCubic2346.midpoint) i j : ℝ) /
        ((outputScale * scale : ℤ) : ℝ) at entry
    rw [den_eq] at entry
    rw [sub_div]
    linarith only [entry]
  have upper (j : Fin 64) :
      (normal_output * A) i j ≤
        (((normalData * ProjectedCubic2346.midpoint) i j : ℝ) + (WeightedBox.widths normalData width i j : ℝ)) /
          (denom : ℝ) := by
    have entry := (abs_le.mp (coefficient j)).2
    change (normal_output * A) i j - ((normalData * ProjectedCubic2346.midpoint) i j : ℝ) /
      ((outputScale * scale : ℤ) : ℝ) ≤
      (WeightedBox.widths normalData width i j : ℝ) / ((outputScale * scale : ℤ) : ℝ) at entry
    rw [den_eq] at entry
    rw [add_div]
    linarith only [entry]
  have sum_low : ((groupedMid i k : ℝ) - (groupedRad i k : ℝ)) / (denom : ℝ) ≤
      ∑ j ∈ columns k, (normal_output * A) i j := by
    simpa only [groupedMid, groupedRad, Int.cast_sum, ← Finset.sum_sub_distrib, ← Finset.sum_div]
      using Finset.sum_le_sum (fun j (_ : j ∈ columns k) => lower j)
  have sum_high : (∑ j ∈ columns k, (normal_output * A) i j) ≤
      ((groupedMid i k : ℝ) + (groupedRad i k : ℝ)) / (denom : ℝ) := by
    simpa only [groupedMid, groupedRad, Int.cast_sum, ← Finset.sum_add_distrib, ← Finset.sum_div]
      using Finset.sum_le_sum (fun j (_ : j ∈ columns k) => upper j)
  have ilow : ((coefficients i k).lo : ℝ) * (denom : ℝ) ≤
      (grid : ℝ) * ((groupedMid i k : ℝ) - (groupedRad i k : ℝ)) := by
    exact_mod_cast (integer_bounds i k).1
  have ihigh : (grid : ℝ) * ((groupedMid i k : ℝ) + (groupedRad i k : ℝ)) ≤
      ((coefficients i k).hi : ℝ) * (denom : ℝ) := by
    exact_mod_cast (integer_bounds i k).2
  change ((coefficients i k).lo : ℝ) ≤ (grid : ℝ) * (∑ j ∈ columns k, (normal_output * A) i j) ∧
    (grid : ℝ) * (∑ j ∈ columns k, (normal_output * A) i j) ≤ ((coefficients i k).hi : ℝ)
  have left := (le_div_iff₀ den_pos).mpr ilow
  have right := (div_le_iff₀ den_pos).mpr ihigh
  rw [mul_div_assoc] at left right
  exact ⟨left.trans (mul_le_mul_of_nonneg_left sum_low hg),
    (mul_le_mul_of_nonneg_left sum_high hg).trans right⟩

#print axioms weighted_entries
run_cmd do
  for ax in ← Lean.collectAxioms ``weighted_entries do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346CubicCap
