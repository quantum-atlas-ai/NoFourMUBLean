import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open Finset
namespace MUB6Joint.SideSigns

/-- A sine mode can use the rounded sine and cosine at its source center throughout a small physical box. -/
theorem sine_linear (a z s c ε d : ℝ) (sn : |Real.sin a - s| ≤ ε)
    (cs : |Real.cos a - c| ≤ ε) (small : |z| ≤ d) (unit : d ≤ 1) :
    |Real.sin (a+z) - (s+c*z)| ≤ d^2 + ε*(1+d) := by
  have d0 := (abs_nonneg z).trans small
  have e0 := (abs_nonneg _).trans sn
  have cz : |Real.cos z-1| ≤ d^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    have zs : z^2 ≤ d^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) small 2
    linarith only [Real.one_sub_sq_div_two_le_cos (x := z), zs]
  have sz : |Real.sin z-z| ≤ d^2/2 := by
    rw [abs_sub_comm]
    apply (Real.abs_sub_sin_le z).trans
    have h := pow_le_pow_left₀ (abs_nonneg z) small 3
    have h' := mul_le_mul_of_nonneg_left unit (sq_nonneg d)
    nlinarith only [h, h', sq_nonneg d]
  have split : Real.sin (a+z) - (s+c*z) =
      (Real.sin a-s) + (Real.cos a-c)*z +
      (Real.sin a*(Real.cos z-1) + Real.cos a*(Real.sin z-z)) := by rw [Real.sin_add]; ring
  rw [split]
  calc
    _ ≤ (|Real.sin a-s| + |(Real.cos a-c)*z|) +
          (|Real.sin a*(Real.cos z-1)| + |Real.cos a*(Real.sin z-z)|) :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) (abs_add_le ..))
    _ ≤ (ε + ε*d) + (1*(d^2/2) + 1*(d^2/2)) := by
      simp only [abs_mul]
      exact add_le_add (add_le_add sn (mul_le_mul cs small (abs_nonneg _) e0))
        (add_le_add (mul_le_mul (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
          cz (abs_nonneg _) zero_le_one)
        (mul_le_mul (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) sz (abs_nonneg _) zero_le_one))
    _ = _ := by ring

/-- A first-order box bound that combines the linear coefficients of all sine modes before taking absolute values. -/
theorem summed_lower {K J : Type*} [Fintype K] [Fintype J]
    (base s c : K → ℝ) (B : K → J → ℝ) (x R : J → ℝ) (d : K → ℝ) (ε : ℝ)
    (sn : ∀ k, |Real.sin (base k)-s k| ≤ ε) (cs : ∀ k, |Real.cos (base k)-c k| ≤ ε)
    (cap : ∀ j, |x j| ≤ R j) (width : ∀ k, ∑ j, |B k j| *R j ≤ d k) (unit : ∀ k, d k ≤ 1) :
    (∑ k, s k) - (∑ j, |∑ k, c k*B k j| *R j) - (∑ k, ((d k)^2 + ε*(1+d k))) ≤
      ∑ k, Real.sin (base k + ∑ j, B k j*x j) := by
  classical
  let z (k : K) := ∑ j, B k j*x j
  have hz (k : K) : |z k| ≤ d k :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cap j) (abs_nonneg _)).trans (width k))
  have term (k : K) : s k+c k*z k-((d k)^2+ε*(1+d k)) ≤ Real.sin (base k+z k) := by
    have h := (abs_le.mp (sine_linear _ _ _ _ _ _ (sn k) (cs k) (hz k) (unit k))).1
    linarith only [h]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun k _ => term k)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at total
  have commute : (∑ k, c k*z k) = ∑ j, (∑ k, c k*B k j)*x j := by
    simp only [z, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have grad : -(∑ j, |∑ k, c k*B k j| *R j) ≤ ∑ k, c k*z k := by
    rw [commute, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro j _
    apply le_trans _ (neg_abs_le ((∑ k, c k*B k j)*x j))
    rw [abs_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (cap j) (abs_nonneg _)
  exact le_trans (by linarith only [grad]) total

#print axioms summed_lower
end MUB6Joint.SideSigns
