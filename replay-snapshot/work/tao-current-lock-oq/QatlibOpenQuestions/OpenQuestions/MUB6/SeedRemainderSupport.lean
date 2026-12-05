module

public import QatlibOpenQuestions.OpenQuestions.MUB6.DirectionSupport
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace QatlibDev.OpenQuestions.MUB6

/-- The two complex seed remainder equations contribute their two real
Euclidean support bounds. The radius enters only through its square. -/
theorem seed_pair_remainder_support (u v rho tau : ℂ) (Rs : ℝ)
    (hRho : Complex.normSq rho ≤ (Rs ^ 2 / 2) ^ 2)
    (hTau : Complex.normSq tau ≤ (Rs ^ 2 / 2) ^ 2) :
    -(star u * rho).re - (star v * tau).re ≤
      (Rs ^ 2 / 2) *
        (Real.sqrt (Complex.normSq u) + Real.sqrt (Complex.normSq v)) := by
  have hRadius : 0 ≤ Rs ^ 2 / 2 :=
    div_nonneg (sq_nonneg Rs) (by norm_num)
  have hRhoSum :
      (∑ _ : Fin 1, Complex.normSq rho) ≤ (Rs ^ 2 / 2) ^ 2 := by
    simpa only [Fin.sum_univ_one] using hRho
  have hTauSum :
      (∑ _ : Fin 1, Complex.normSq tau) ≤ (Rs ^ 2 / 2) ^ 2 := by
    simpa only [Fin.sum_univ_one] using hTau
  have hU : -(star u * rho).re ≤
      (Rs ^ 2 / 2) * Real.sqrt (Complex.normSq u) := by
    simpa only [Fin.sum_univ_one, one_mul, one_pow, mul_one] using
      flat_remainder_support_bound
        (fun _ : Fin 1 => u) (fun _ : Fin 1 => rho)
        (fun _ : Fin 1 => (1 : ℝ)) (Rs ^ 2 / 2) hRadius hRhoSum
  have hV : -(star v * tau).re ≤
      (Rs ^ 2 / 2) * Real.sqrt (Complex.normSq v) := by
    simpa only [Fin.sum_univ_one, one_mul, one_pow, mul_one] using
      flat_remainder_support_bound
        (fun _ : Fin 1 => v) (fun _ : Fin 1 => tau)
        (fun _ : Fin 1 => (1 : ℝ)) (Rs ^ 2 / 2) hRadius hTauSum
  calc
    -(star u * rho).re - (star v * tau).re =
        -(star u * rho).re + -(star v * tau).re := by ring
    _ ≤ (Rs ^ 2 / 2) * Real.sqrt (Complex.normSq u) +
        (Rs ^ 2 / 2) * Real.sqrt (Complex.normSq v) := add_le_add hU hV
    _ = _ := by ring

end QatlibDev.OpenQuestions.MUB6
