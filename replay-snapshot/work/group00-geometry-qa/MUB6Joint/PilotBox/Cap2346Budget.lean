import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346Budget

/-- Rational radius bounding the Gram root after the posterior residual estimate. -/
def normalRadius : ℚ := 118 / 100000

/-- A rational bound for the sharper center displacement after projection to the target. -/
def centerBound : ℚ := 1913 / 480000

/-- A conservative budget using Frobenius bounds for the weighted tensor boxes. -/
def remainderBound : ℚ := 197/10000 + (156/5)*normalRadius +
  984*normalRadius^2/2 + 3386*normalRadius^3/6

/-- The projected correction, center displacement and exact predictor budget
sum to strictly less than the normalized radius of the target. -/
theorem fits : (15 / 16 : ℚ) + remainderBound + centerBound < 1 := by
  decide +kernel

/-- The same rational budget bounds the real target normalized norm. -/
theorem interior {prediction remainder center normTarget : ℝ}
    (pred : prediction ≤ 15 / 16)
    (rem : remainder ≤ (remainderBound : ℝ))
    (gap : center ≤ (centerBound : ℝ))
    (total : normTarget ≤ prediction + remainder + center) :
    normTarget < 1 := by
  have budget : (15 / 16 : ℝ) + (remainderBound : ℝ) + (centerBound : ℝ) < 1 := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
      (Rat.cast_lt (K := ℝ)).mpr fits
  linarith only [pred, rem, gap, total, budget]

#print axioms interior
run_cmd do
  for decl in [``fits, ``interior] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346Budget
