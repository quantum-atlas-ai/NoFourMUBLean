import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2634
import MUB6Joint.PilotBox.CenteredBoxNorm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FrobeniusSplitOperatorMixed2634
open Matrix TangentArithmetic
open FrobeniusRowDataMixed2634 (columns entry midpointData widthData)

/-- The unchanged common scale of the projected interval. -/
abbrev scale : ℤ := FrobeniusRowDataMixed2634.scale

/-- The radii use the same integer scale as the interval midpoints. -/
abbrev widthScale : ℤ := scale

/-- The original integer matrix of interval midpoints. -/
def midpoint : Matrix (Fin 21) (Fin columns) ℤ :=
  Matrix.of fun i j => entry midpointData i j

/-- The original integer matrix of entrywise outward radii. -/
def width : Matrix (Fin 21) (Fin columns) ℤ :=
  Matrix.of fun i j => entry widthData i j

private theorem mass_le :
    ((∑ i, ∑ j, (absInt (midpoint i j)+width i j)^2 : ℤ) : ℚ)/(scale : ℚ)^2 ≤
      (732797/32768 : ℚ)^2 := by
  let total : ℤ := ∑ i, ∑ j, (absInt (midpoint i j)+width i j)^2
  have mass_eq : FrobeniusRowDataMixed2634.mass = total := by
    simp only [FrobeniusRowDataMixed2634.mass, FrobeniusRowDataMixed2634.rowMass, FrobeniusRowDataMixed2634.rowWeights, FrobeniusRowDataMixed2634.entry, total, List.sum_ofFn, midpoint, width, Matrix.of_apply, absInt]
  have checked : total * (32768 : ℤ)^2 ≤ (scale*732797)^2 := by
    simpa only [mass_eq] using FrobeniusSplitRowsMixed2634.checked
  have checkedQ : (total : ℚ) * (32768 : ℚ)^2 ≤ ((scale : ℚ)*732797)^2 := by
    exact_mod_cast checked
  have positive : (0 : ℚ) < scale := by
    exact_mod_cast (show (0 : ℤ) < scale by decide +kernel)
  change (total : ℚ)/(scale : ℚ)^2 ≤ (732797/32768 : ℚ)^2
  apply (div_le_iff₀ (sq_pos_of_pos positive)).mpr
  calc
    (total : ℚ) ≤ ((scale : ℚ)*732797)^2 / (32768 : ℚ)^2 :=
      (le_div_iff₀ (by norm_num)).mpr checkedQ
    _ = (732797/32768 : ℚ)^2 * (scale : ℚ)^2 := by ring

/-- The cleared integer mass bound certifies the Euclidean operator norm throughout the interval. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin columns) ℝ)
    (inside : ∀ i j, |a i j - (midpoint i j : ℝ)/(scale : ℝ)| ≤ (width i j : ℝ)/(widthScale : ℝ))
    (v : EuclideanSpace ℝ (Fin columns)) : ‖Matrix.toEuclideanLin a v‖ ≤
      (732797/32768 : ℝ)*‖v‖ := by
  have bound := CenteredBoxNorm.norm_le a midpoint width scale (by decide +kernel)
    (732797/32768 : ℚ) (by decide +kernel) inside mass_le v
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using bound

#print axioms operator_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``operator_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusSplitOperatorMixed2634
