import QatlibOpenQuestions.OpenQuestions.MUB6.OriginalScalarAudit

/-! Full-type consumers and the ten original finite arithmetic examples.
They audit the fixed manuscript constants, not global coverage or machine arithmetic. -/

set_option autoImplicit false

namespace QatlibOpenQuestionsTests.MUB6OriginalScalarAuditRegression

example :
    |(884279719003555 / 281474976710656 : ℝ) - Real.pi| < 1225418 / 10^22 :=
  QatlibOpenQuestions.OpenQuestions.MUB6.OriginalScalarAudit.pi_literal_error

set_option exponentiation.threshold 512 in
example (scale quotient : ℝ) (hs : 1 ≤ scale) (hq : 0 ≤ quotient) :
    (2 / 10^16 : ℝ) * (101*scale + quotient) + 1/10^300 <
      (9 / 10^11 : ℝ)*scale + (1 / 10^12 : ℝ)*quotient :=
  QatlibOpenQuestions.OpenQuestions.MUB6.OriginalScalarAudit.signed_addition_surplus scale quotient hs hq

example : (786/1000 : ℚ)^20 / Nat.factorial 20 < 3330/10^24 := by norm_num
example : (786/1000 : ℚ)^21 / Nat.factorial 21 < 1247/10^25 := by norm_num
example : Nat.choose 116 5 = 160389488 := by decide +kernel
example : Nat.choose 115 4 = 6913340 := by decide +kernel
example : (203/1000 : ℚ)^2*(1+10/(1239/1000)^2)+1/10^7 < 32/100 := by norm_num
example : (203/1000 : ℚ)*(245/100+2)/(1239/1000)+1/10^7 < 74/100 := by norm_num
example : (208 : ℚ)*(1/10^6)^2*(100001/100000)^2 < (15/10^6)^2 := by norm_num
example : (203/1000 : ℚ)^2+4*((22/7)/64)^2 < (226/1000)^2 := by norm_num
example : (30001/10^6 : ℚ)^2*10*(43/10^12)^2 < (41/10^13)^2 := by norm_num
example : (30001/10^6 : ℚ)^2*10*(9/10^11)^2 < (86/10^13)^2 := by norm_num

end QatlibOpenQuestionsTests.MUB6OriginalScalarAuditRegression
