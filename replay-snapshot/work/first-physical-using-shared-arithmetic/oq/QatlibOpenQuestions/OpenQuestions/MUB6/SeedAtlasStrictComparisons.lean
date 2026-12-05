module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasStrictEndpoints
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Interpret the verified signed endpoint comparisons at their original rational scales.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.StrictEndpoints

/-- The approximated constant term less the four Frobenius bounds, the fifth-order remainder and character error. -/
def estimate (s : Endpoint) : ℚ :=
  (s.center:ℚ)/2^50 - ((s.first+s.second+s.third+s.fourth : Nat):ℚ)/2^40 -
    (1+(1:ℚ)/2^29)*(s.tail:ℚ)/(120*(2^40)^5) - 5038848/2^29

theorem scaled_estimate (s : Endpoint) : estimate s * (denominator:ℚ) = (numerator s:ℚ) := by
  unfold estimate denominator numerator
  push_cast
  ring

/-- Every one of the 2,775 original scalar Taylor enclosures clears a half unit, at the stated scales. -/
theorem all_estimates (i : Fin 2775) : (1:ℚ)/2 < estimate (atSeed i) := by
  have pos : (0:ℚ) < denominator := by norm_num [denominator]
  have h : (denominator : ℚ) < 2*(numerator (atSeed i):ℚ) := by exact_mod_cast lower i
  have z : (1:ℚ)/2 < (numerator (atSeed i):ℚ)/(denominator:ℚ) := (lt_div_iff₀ pos).mpr (by linarith)
  rwa [← (eq_div_iff pos.ne').mpr (scaled_estimate _)] at z

#print axioms all_estimates
run_cmd do
  for ax in ← Lean.collectAxioms ``all_estimates do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.StrictEndpoints
