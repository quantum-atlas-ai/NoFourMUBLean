import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedFiniteCenters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator
namespace QatlibDev.OpenQuestions.MUB6.SignedSeed

private theorem sharp_real_rounding (a t y : ℝ)
    (ha : 0 ≤ a) (haBound : a ≤ 1/48)
    (htBound : t^2 ≤ 1/72)
    (hy : 0 ≤ y) (hysq : y^2=1/2+t-a) :
    a+(y-r)^2 ≤ (6*a+9*t^2)/5 := by
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrsq := r_sq
  have htlo : -(1/8 : ℝ) ≤ t := by nlinarith
  have hyhalf : 1/2 ≤ y := by
    have hlow : (17/48 : ℝ) ≤ y^2 := by nlinarith
    nlinarith
  have hrhalf : 1/2 ≤ r := by nlinarith
  have hplus : 1 ≤ y+r := by linarith
  have hmult : (y-r)*(y+r) = t-a := by nlinarith
  have hprod : (y-r)^2*(y+r)^2=(t-a)^2 := by
    calc
      _ = ((y-r)*(y+r))^2 := by ring
      _ = (t-a)^2 := by rw [hmult]
  have hplussq : 1 ≤ (y+r)^2 := by nlinarith
  have hround : (y-r)^2 ≤ (t-a)^2 := by
    have hp := mul_nonneg (sq_nonneg (y-r))
      (sub_nonneg.mpr hplussq)
    nlinarith [hprod]
  have hpol : (t-a)^2 ≤ (3/2 : ℝ)*t^2+3*a^2 := by
    nlinarith [sq_nonneg (t+2*a)]
  have ha2 : 3*a^2 ≤ a/16 := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr haBound)]
  nlinarith [sq_nonneg t]

/-- The exact flat residual buys five times the scalar rounding error
once the per-entry residual is at most 1/8. -/
theorem sharp_scalar_rounding (u : ℂ)
    (he : 9*(Complex.normSq u-1/2)^2 + 6*u.re^2 ≤ (1/8 : ℝ)) :
    ∃ b : Bool,
      5*Complex.normSq (u-vertexEntry b) ≤
        9*(Complex.normSq u-1/2)^2 + 6*u.re^2 := by
  let a : ℝ := u.re^2
  let t : ℝ := Complex.normSq u-1/2
  let y : ℝ := |u.im|
  have ha : 0 ≤ a := sq_nonneg _
  have haBound : a ≤ 1/48 := by dsimp [a] at *; nlinarith [sq_nonneg t]
  have htBound : t^2 ≤ 1/72 := by dsimp [t] at *; nlinarith [sq_nonneg u.re]
  have hysq : y^2=1/2+t-a := by
    dsimp [y,t,a]
    rw [Complex.normSq_apply, sq_abs]
    ring
  have hround := sharp_real_rounding a t y ha haBound htBound
    (abs_nonneg _) hysq
  by_cases hneg : 0 ≤ u.im
  · refine ⟨true, ?_⟩
    have hv : Complex.normSq (u-vertexEntry true) = a+(y-r)^2 := by
      simp [vertexEntry,a,y,Complex.normSq_apply,Complex.mul_re,
        Complex.mul_im,abs_of_nonneg hneg]
      ring
    rw [hv]
    dsimp [t,a] at hround ⊢
    linarith
  · refine ⟨false, ?_⟩
    have hn : u.im ≤ 0 := le_of_not_ge hneg
    have hv : Complex.normSq (u-vertexEntry false)=a+(y-r)^2 := by
      simp [vertexEntry,a,y,Complex.normSq_apply,Complex.mul_re,
        Complex.mul_im,abs_of_nonpos hn]
      ring
    rw [hv]
    dsimp [t,a] at hround ⊢
    linarith

end QatlibDev.OpenQuestions.MUB6.SignedSeed
