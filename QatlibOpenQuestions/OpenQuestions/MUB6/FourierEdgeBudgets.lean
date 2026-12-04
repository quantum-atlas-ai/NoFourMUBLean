module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierEdgeData
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Image and lift budgets for the published F6-012 ball

The inequalities use the original dyadic radius and remainder and the rational
operator bounds of the center predictor. The normal correction used here is
bounded by 1/500.
oq_supports: mub6
-/
public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.FourierEdgeBudgets
open FourierEdgeData

/-- The horizontal image bound fits the published X neighborhood. -/
theorem image_budget :
    (1001/1000 : ℚ) * radius + (6/5) * radius^2 / 2 + (1001/1000) * (1/500) < xRadius := by
  decide +kernel

/-- The center discrepancy, dephasing, and normal remainder fit the published phase tube. -/
theorem lift_budget :
    (1/1000000000000 : ℚ) + radius / 100000 + 3 * radius^2 / 2 + 6 * (1/500) < normal := by
  decide +kernel

/-- The same strict image inequality on the physical real phase space. -/
theorem real_image :
    (1001/1000 : ℝ) * (radius : ℝ) + (6/5) * (radius : ℝ)^2 / 2 + (1001/1000) * (1/500) < (xRadius : ℝ) := by
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr image_budget

/-- The strict real phase tube budget at the released radius. -/
theorem real_lift :
    (1/1000000000000 : ℝ) + (radius : ℝ) / 100000 + 3 * (radius : ℝ)^2 / 2 + 6 * (1/500) < (normal : ℝ) := by
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr lift_budget

#print axioms real_image
#print axioms real_lift
run_cmd do
  for decl in #[``real_image, ``real_lift] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end QatlibOpenQuestions.MUB6.FourierEdgeBudgets
