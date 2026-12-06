import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2346
import MUB6Joint.PilotBox.CenteredBoxNorm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FrobeniusSplitOperatorQuartic2346
open Matrix TangentArithmetic
open FrobeniusRowDataQuartic2346 (columns entry midpointData widthData)

/-- The unchanged common scale of the projected interval. -/
abbrev scale : ℤ := FrobeniusRowDataQuartic2346.scale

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
      (10069105/32768 : ℚ)^2 := by
  let total : ℤ := ∑ i, ∑ j, (absInt (midpoint i j)+width i j)^2
  have mass_eq : FrobeniusRowDataQuartic2346.mass = total := by
    simp only [FrobeniusRowDataQuartic2346.mass, FrobeniusRowDataQuartic2346.rowMass, FrobeniusRowDataQuartic2346.rowWeights, FrobeniusRowDataQuartic2346.entry, total, List.sum_ofFn, midpoint, width, Matrix.of_apply, absInt]
    rfl
  have checked : total * (32768 : ℤ)^2 ≤ (scale*10069105)^2 := by
    simpa only [mass_eq] using FrobeniusSplitRowsQuartic2346.checked
  have checkedQ : (total : ℚ) * (32768 : ℚ)^2 ≤ ((scale : ℚ)*10069105)^2 := by
    exact_mod_cast checked
  have positive : (0 : ℚ) < scale := by
    exact_mod_cast (show (0 : ℤ) < scale by decide +kernel)
  change (total : ℚ)/(scale : ℚ)^2 ≤ (10069105/32768 : ℚ)^2
  apply (div_le_iff₀ (sq_pos_of_pos positive)).mpr
  calc
    (total : ℚ) ≤ ((scale : ℚ)*10069105)^2 / (32768 : ℚ)^2 :=
      (le_div_iff₀ (by norm_num)).mpr checkedQ
    _ = (10069105/32768 : ℚ)^2 * (scale : ℚ)^2 := by ring

/-- The cleared integer mass bound certifies the Euclidean operator norm throughout the interval. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin columns) ℝ)
    (inside : ∀ i j, |a i j - (midpoint i j : ℝ)/(scale : ℝ)| ≤ (width i j : ℝ)/(widthScale : ℝ))
    (v : EuclideanSpace ℝ (Fin columns)) : ‖Matrix.toEuclideanLin a v‖ ≤
      (10069105/32768 : ℝ)*‖v‖ := by
  have bound := CenteredBoxNorm.norm_le a midpoint width scale (by decide +kernel)
    (10069105/32768 : ℚ) (by decide +kernel) inside mass_le v
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using bound

#print axioms operator_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``operator_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusSplitOperatorQuartic2346
