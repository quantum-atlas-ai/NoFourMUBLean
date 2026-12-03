module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace QatlibDev.OpenQuestions.MUB6

/-- Support of the seed ball and angular box for one shared direction.
The coefficients must come from the entire weighted linear system. -/
theorem shared_linear_support_bound
    (gs s : Fin 9 → ℝ) (gtheta theta : Fin 4 → ℝ)
    (Rs h : ℝ)
    (hRs : 0 ≤ Rs)
    (hSeed : (∑ k, s k ^ 2) ≤ Rs ^ 2)
    (hTheta : ∀ k, |theta k| ≤ h) :
    -((∑ k, gs k * s k) + (∑ k, gtheta k * theta k)) ≤
      Rs * Real.sqrt (∑ k, gs k ^ 2) +
        h * (∑ k, |gtheta k|) := by
  have hSqrtSeed : Real.sqrt (∑ k, s k ^ 2) ≤ Rs := by
    calc
      _ ≤ Real.sqrt (Rs ^ 2) := Real.sqrt_le_sqrt hSeed
      _ = Rs := Real.sqrt_sq hRs
  have hCS :
      -(∑ k, gs k * s k) ≤
        Real.sqrt (∑ k, gs k ^ 2) *
          Real.sqrt (∑ k, s k ^ 2) := by
    simpa only [neg_mul, Finset.sum_neg_distrib, neg_sq] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun k => -gs k) s
  have hSeedSupport :
      -(∑ k, gs k * s k) ≤
        Rs * Real.sqrt (∑ k, gs k ^ 2) := by
    calc
      _ ≤ Real.sqrt (∑ k, gs k ^ 2) *
          Real.sqrt (∑ k, s k ^ 2) := hCS
      _ ≤ Real.sqrt (∑ k, gs k ^ 2) * Rs :=
        mul_le_mul_of_nonneg_left hSqrtSeed (Real.sqrt_nonneg _)
      _ = _ := mul_comm _ _
  have hThetaEntry (k : Fin 4) :
      -(gtheta k * theta k) ≤ h * |gtheta k| := by
    calc
      _ ≤ |gtheta k * theta k| := neg_le_abs _
      _ = |gtheta k| * |theta k| := abs_mul _ _
      _ ≤ |gtheta k| * h :=
        mul_le_mul_of_nonneg_left (hTheta k) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hThetaSupport :
      -(∑ k, gtheta k * theta k) ≤
        h * (∑ k, |gtheta k|) := by
    calc
      _ = ∑ k, -(gtheta k * theta k) := by
        rw [Finset.sum_neg_distrib]
      _ ≤ ∑ k, h * |gtheta k| :=
        Finset.sum_le_sum fun k _ => hThetaEntry k
      _ = _ := by rw [Finset.mul_sum]
  linarith

/-- The flat remainder support is bounded by the real Euclidean norm of
the real and imaginary coordinates, without a function-space norm. -/
theorem flat_remainder_support_bound
    {ι : Type} [Fintype ι]
    (D R : ι → ℂ) (y : ι → ℝ) (Er : ℝ)
    (hEr : 0 ≤ Er)
    (hR : (∑ i, Complex.normSq (R i)) ≤ Er ^ 2) :
    -(∑ i, y i * (star (D i) * R i).re) ≤
      Er * Real.sqrt (∑ i, Complex.normSq (D i) * (y i ^ 2)) := by
  let f : ι × Bool → ℝ := fun p =>
    if p.2 then -(y p.1 * (D p.1).re)
    else -(y p.1 * (D p.1).im)
  let g : ι × Bool → ℝ := fun p =>
    if p.2 then (R p.1).re else (R p.1).im
  have hFG :
      (∑ p, f p * g p) =
        -(∑ i, y i * (star (D i) * R i).re) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    change
      (∑ i, (-(y i * (D i).re) * (R i).re +
        -(y i * (D i).im) * (R i).im)) =
          -(∑ i, y i * (star (D i) * R i).re)
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hF2 :
      (∑ p, f p ^ 2) =
        ∑ i, Complex.normSq (D i) * (y i ^ 2) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    change
      (∑ i, ((-(y i * (D i).re)) ^ 2 +
        (-(y i * (D i).im)) ^ 2)) =
          ∑ i, Complex.normSq (D i) * (y i ^ 2)
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.normSq_apply]
    ring
  have hG2 :
      (∑ p, g p ^ 2) = ∑ i, Complex.normSq (R i) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    change
      (∑ i, ((R i).re ^ 2 + (R i).im ^ 2)) =
        ∑ i, Complex.normSq (R i)
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.normSq_apply]
    ring
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g
  rw [hFG, hF2, hG2] at hCS
  have hSqrtR : Real.sqrt (∑ i, Complex.normSq (R i)) ≤ Er := by
    calc
      _ ≤ Real.sqrt (Er ^ 2) := Real.sqrt_le_sqrt hR
      _ = Er := Real.sqrt_sq hEr
  calc
    _ ≤ Real.sqrt (∑ i, Complex.normSq (D i) * (y i ^ 2)) *
        Real.sqrt (∑ i, Complex.normSq (R i)) := hCS
    _ ≤ Real.sqrt (∑ i, Complex.normSq (D i) * (y i ^ 2)) * Er :=
      mul_le_mul_of_nonneg_left hSqrtR (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

end QatlibDev.OpenQuestions.MUB6
