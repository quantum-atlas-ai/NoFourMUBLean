module

public import Init.Data.Rat.Basic

/-! # Arithmetic for integer polynomials with rational endpoints -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.Foundations.RationalPolynomial

/-- Multiply a polynomial in ascending order by a linear factor a + b x. -/
def mulLinear (a b : Int) : List Int → List Int
  | [] => []
  | c :: cs => a * c :: addShift (b * c) cs
where
  addShift (carry : Int) : List Int → List Int
    | [] => [carry]
    | c :: cs => (a * c + carry) :: addShift (b * c) cs

/-- Polynomial integration between two rational endpoints by its monomial antiderivative. -/
def windowIntegral (a b : Rat) : Nat → List Int → Rat
  | _, [] => 0
  | n, c :: cs =>
    (Rat.ofInt c) * (b ^ (n + 1) - a ^ (n + 1)) / (Rat.ofInt (Int.ofNat (n + 1))) +
      windowIntegral a b (n + 1) cs

end QatlibOpenQuestions.Foundations.RationalPolynomial
