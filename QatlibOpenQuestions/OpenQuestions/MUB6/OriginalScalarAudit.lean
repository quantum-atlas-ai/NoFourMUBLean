module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Scalar obligations in the fixed MUB6 rounding manuscript

These two real inequalities audit constants in `openai/math` at
`fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`, in `rounding.tex` at labels
`round:pi-error`, `round:ell-upper-code`, and `round:frames`.

The source is `OriginalScalarAuditProbe.lean` in the preserved PR603 research
archive, blob `ad0b43e3dd96e93a29fa214d348036ccc12f0bba`, from the legacy
`TMYTiMidlY/qatlas-lean-lib` history. These statements concern real arithmetic;
they do not establish IEEE-754 semantics, execute the original source, or
certify a global four-basis exclusion.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibOpenQuestions.OpenQuestions.MUB6.OriginalScalarAudit

/-- Check the rational value reported as a binary64 literal against actual pi. -/
theorem pi_literal_error :
    |(884279719003555 / 281474976710656 : ℝ) - Real.pi| < 1225418 / 10^22 := by
  apply abs_lt.mpr
  constructor
  · nlinarith [Real.pi_lt_d20]
  · nlinarith [Real.pi_gt_d20]

set_option exponentiation.threshold 512 in
/-- The real surplus inequality remains strict even with cancellation.
This does not assert that machine operations realize the stated bounds. -/
theorem signed_addition_surplus (scale quotient : ℝ)
    (hs : 1 ≤ scale) (hq : 0 ≤ quotient) :
    (2 / 10^16 : ℝ) * (101*scale + quotient) + 1/10^300 <
      (9 / 10^11 : ℝ)*scale + (1 / 10^12 : ℝ)*quotient := by
  have hp : (10 : ℝ)^16 ≤ 10^300 := pow_le_pow_right₀ (by norm_num) (by decide)
  have ht := one_div_le_one_div_of_le (show 0 < (10 : ℝ)^16 by norm_num) hp
  norm_num at ht ⊢
  linarith

end QatlibOpenQuestions.OpenQuestions.MUB6.OriginalScalarAudit
