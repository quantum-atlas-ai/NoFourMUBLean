/-
Copyright note: research draft for pursuit semidirect-hsp (not part of the main library).

# G3 · a-率必要性（定理 N）的初等形式化

数学陈述（Q = |ι|）：设 p : ι → ℝ 满足 p ≥ 0、∑ p = 1；χ : ι → ℂ 满足
∀ i, normSq (χ i) = 1 且 ∑ i, χ i = 0（非平凡特征标）。则

  normSq (∑ i, p i * χ i) ≤ 4 * (1 - (∑ i, √(p i))^2 / |ι|)

证明路线（初等，无 Fourier/算子语言）：
1. s := ∑ √p, c := 1/√Q, f i := √(p i)；
2. ∑ (f - c)^2 = 2 - 2cs，∑ (f + c)^2 = 2 + 2cs；
3. Cauchy–Schwarz：∑ |p - 1/Q| = ∑ |f-c||f+c| ≤ √((2-2cs)(2+2cs)) = √(4(1-s²/Q))；
4. 三角不等式 + ‖χ‖ = 1：normSq (∑ (p-1/Q)χ) ≤ (∑ |p-1/Q|)^2；
5. ∑ p χ = ∑ (p-1/Q) χ（用 ∑ χ = 0）；
6. 收尾：normSq ≤ 4(1-s²/Q)。

第二块：对每个 x 用第一块再平均，得 rho ≤ 4(1-P)。
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-!
oq_supports: semidirect-hsp

Fixed research source: PR #232 at b3a14e80e689e88279cdd20f48a70fc9a95e137d.
This module preserves the original declaration namespaces and mathematical scope.
See pursuits/semidirect-hsp/consolidation.md for source and validation boundaries.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

namespace G3

/-! ## 一、纯代数展开引理 -/

/-- ∑ (f - c)^2 的展开式。 -/
lemma sum_sq_sub {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) :
    (∑ i, (f i - c) ^ 2)
      = (∑ i, (f i) ^ 2) - 2 * c * (∑ i, f i) + (Fintype.card ι : ℝ) * c ^ 2 := by
  have h1 : ∀ i, (f i - c) ^ 2 = (f i) ^ 2 - 2 * c * f i + c ^ 2 := by intro i; ring
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ (univ : Finset ι)) => h1 i)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- ∑ (f + c)^2 的展开式。 -/
lemma sum_sq_add {ι : Type*} [Fintype ι] (f : ι → ℝ) (c : ℝ) :
    (∑ i, (f i + c) ^ 2)
      = (∑ i, (f i) ^ 2) + 2 * c * (∑ i, f i) + (Fintype.card ι : ℝ) * c ^ 2 := by
  have h1 : ∀ i, (f i + c) ^ 2 = (f i) ^ 2 + 2 * c * f i + c ^ 2 := by intro i; ring
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ (univ : Finset ι)) => h1 i)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## 二、复数的模方估计（三角不等式 + ‖χ‖ = 1） -/

/-- 若 χ 的逐点模方为 1，则 ‖∑ g i * χ i‖² ≤ (∑ |g i|)²。 -/
lemma complex_normSq_sum_le {ι : Type*} [Fintype ι] (g : ι → ℝ) (χ : ι → ℂ)
    (hχ : ∀ i, Complex.normSq (χ i) = 1) :
    Complex.normSq (∑ i, ((g i : ℝ) : ℂ) * χ i) ≤ (∑ i, |g i|) ^ 2 := by
  have hχn : ∀ i, ‖χ i‖ = 1 := by
    intro i
    have h := hχ i
    rw [Complex.normSq_eq_norm_sq] at h
    rcases sq_eq_one_iff.mp h with h1 | h1
    · exact h1
    · have h2 := norm_nonneg (χ i)
      rw [h1] at h2
      linarith
  have hnorm : ∀ i, ‖((g i : ℝ) : ℂ) * χ i‖ = |g i| := by
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hχn i, mul_one]
  have h1 : ‖∑ i, ((g i : ℝ) : ℂ) * χ i‖ ≤ ∑ i, |g i| := by
    have h := norm_sum_le (Finset.univ : Finset ι) (fun i => ((g i : ℝ) : ℂ) * χ i)
    simpa [hnorm, hχn] using h
  have hS : (0:ℝ) ≤ ∑ i, |g i| := Finset.sum_nonneg (fun i (_ : i ∈ (univ : Finset ι)) => abs_nonneg (g i))
  have hN : (0:ℝ) ≤ ‖∑ i, ((g i : ℝ) : ℂ) * χ i‖ := norm_nonneg _
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [h1, hS, hN]

/-! ## 三、定理 N（a-率必要性，单分布版） -/

theorem stability {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (χ : ι → ℂ) (hχ : ∀ i, Complex.normSq (χ i) = 1)
    (hsum : ∑ i, χ i = 0) :
    Complex.normSq (∑ i, (p i : ℂ) * χ i) ≤
      4 * (1 - (∑ i, Real.sqrt (p i)) ^ 2 / (Fintype.card ι)) := by
  classical
  -- ι 非空（否则 ∑ p = 0 ≠ 1）
  have hcard : Fintype.card ι ≠ 0 := by
    intro h
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp h
    have h0 : (∑ i, p i) = 0 := by simp
    rw [h0] at hp1
    exact zero_ne_one hp1
  have hQpos : (0:ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hcard
  -- 记号
  set Q : ℝ := (Fintype.card ι : ℝ) with hQ
  set f : ι → ℝ := fun i => Real.sqrt (p i) with hf
  set s : ℝ := ∑ i, f i with hs
  set c : ℝ := 1 / Real.sqrt Q with hc
  have hQpos' : 0 < Q := by rw [hQ]; exact hQpos
  have hfsq_i : ∀ i, (f i) ^ 2 = p i := fun i => by
    simpa [hf] using Real.sq_sqrt (hp0 i)
  have hfsq : ∑ i, (f i) ^ 2 = 1 := by
    calc ∑ i, (f i) ^ 2 = ∑ i, p i := Finset.sum_congr rfl (fun i _ => hfsq_i i)
      _ = 1 := hp1
  have hc2 : c ^ 2 = 1 / Q := by
    rw [hc, div_pow, one_pow, Real.sq_sqrt hQpos'.le]
  have hQc : Q * c ^ 2 = 1 := by
    rw [hc2]
    field_simp
  -- δ, δ'
  have hdel : ∑ i, (f i - c) ^ 2 = 2 - 2 * c * s := by
    rw [sum_sq_sub f c, hfsq, ← hs]
    nlinarith [hQc]
  have hdelp : ∑ i, (f i + c) ^ 2 = 2 + 2 * c * s := by
    rw [sum_sq_add f c, hfsq, ← hs]
    nlinarith [hQc]
  -- Cauchy–Schwarz 步
  have hCS : (∑ i, |f i - c| * |f i + c|) ^ 2
      ≤ (∑ i, (f i - c) ^ 2) * (∑ i, (f i + c) ^ 2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => |f i - c|) (fun i => |f i + c|)
  have habs : ∀ i, |(f i) ^ 2 - c ^ 2| = |f i - c| * |f i + c| := by
    intro i
    have h : (f i) ^ 2 - c ^ 2 = (f i - c) * (f i + c) := by ring
    rw [h, abs_mul]
  have hsum_abs : ∑ i, |(f i) ^ 2 - c ^ 2| = ∑ i, |f i - c| * |f i + c| :=
    Finset.sum_congr rfl (fun i _ => habs i)
  have hcs2 : c ^ 2 * s ^ 2 = s ^ 2 / Q := by
    rw [hc2]; ring
  have hprod : (2 - 2 * c * s) * (2 + 2 * c * s) = 4 * (1 - s ^ 2 / Q) := by
    nlinarith [hcs2]
  have hsq_le : (∑ i, |(f i) ^ 2 - c ^ 2|) ^ 2 ≤ 4 * (1 - s ^ 2 / Q) := by
    rw [hsum_abs]
    calc (∑ i, |f i - c| * |f i + c|) ^ 2
        ≤ (∑ i, (f i - c) ^ 2) * (∑ i, (f i + c) ^ 2) := hCS
      _ = (2 - 2 * c * s) * (2 + 2 * c * s) := by rw [hdel, hdelp]
      _ = 4 * (1 - s ^ 2 / Q) := hprod
  have hnn_abs : (0:ℝ) ≤ ∑ i, |(f i) ^ 2 - c ^ 2| :=
    Finset.sum_nonneg (fun i (_ : i ∈ (univ : Finset ι)) => abs_nonneg _)
  have hR : (0:ℝ) ≤ 4 * (1 - s ^ 2 / Q) := le_trans (sq_nonneg _) hsq_le
  -- ∑ |p - 1/Q| ≤ √(4(1-s²/Q))
  have hl1 : ∑ i, |(f i) ^ 2 - c ^ 2| ≤ Real.sqrt (4 * (1 - s ^ 2 / Q)) :=
    (Real.le_sqrt hnn_abs hR).mpr hsq_le
  have hg : ∀ i, p i - 1 / Q = (f i) ^ 2 - c ^ 2 := by
    intro i
    rw [hfsq_i i, hc2]
  have hl1' : ∑ i, |p i - 1 / Q| ≤ Real.sqrt (4 * (1 - s ^ 2 / Q)) := by
    rw [show (∑ i, |p i - 1 / Q|) = ∑ i, |(f i) ^ 2 - c ^ 2| from
      Finset.sum_congr rfl (fun i _ => by rw [hg i])]
    exact hl1
  have hnn_g : (0:ℝ) ≤ ∑ i, |p i - 1 / Q| :=
    Finset.sum_nonneg (fun i (_ : i ∈ (univ : Finset ι)) => abs_nonneg _)
  -- 复数模方估计
  have hcomplex : Complex.normSq (∑ i, ((p i - 1 / Q : ℝ) : ℂ) * χ i)
      ≤ (∑ i, |p i - 1 / Q|) ^ 2 :=
    complex_normSq_sum_le (fun i => p i - 1 / Q) χ hχ
  have hmain : Complex.normSq (∑ i, ((p i - 1 / Q : ℝ) : ℂ) * χ i)
      ≤ 4 * (1 - s ^ 2 / Q) := by
    calc Complex.normSq (∑ i, ((p i - 1 / Q : ℝ) : ℂ) * χ i)
        ≤ (∑ i, |p i - 1 / Q|) ^ 2 := hcomplex
      _ ≤ (Real.sqrt (4 * (1 - s ^ 2 / Q))) ^ 2 := by
          have hsq : (∑ i, |p i - 1 / Q|) ^ 2 ≤ (Real.sqrt (4 * (1 - s ^ 2 / Q))) ^ 2 := by
            have h := Real.sq_sqrt hR
            nlinarith [hl1', hnn_g, Real.sqrt_nonneg (4 * (1 - s ^ 2 / Q)), h]
          exact hsq
      _ = 4 * (1 - s ^ 2 / Q) := Real.sq_sqrt hR
  -- 关键恒等：∑ p χ = ∑ (p - 1/Q) χ
  have h_id : ∑ i, (p i : ℂ) * χ i = ∑ i, ((p i - 1 / Q : ℝ) : ℂ) * χ i := by
    have hterm : ∀ i, (p i : ℂ) * χ i
        = ((p i - 1 / Q : ℝ) : ℂ) * χ i + ((1 / Q : ℝ) : ℂ) * χ i := by
      intro i
      have hsplit : (p i : ℂ) = ((p i - 1 / Q : ℝ) : ℂ) + ((1 / Q : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hsplit, add_mul]
    calc ∑ i, (p i : ℂ) * χ i
        = ∑ i, (((p i - 1 / Q : ℝ) : ℂ) * χ i + ((1 / Q : ℝ) : ℂ) * χ i) :=
          Finset.sum_congr rfl (fun i _ => hterm i)
      _ = ∑ i, ((p i - 1 / Q : ℝ) : ℂ) * χ i + ∑ i, ((1 / Q : ℝ) : ℂ) * χ i :=
          Finset.sum_add_distrib
      _ = ∑ i, ((p i - 1 / Q : ℝ) : ℂ) * χ i + ((1 / Q : ℝ) : ℂ) * ∑ i, χ i := by
          rw [← Finset.mul_sum]
      _ = ∑ i, ((p i - 1 / Q : ℝ) : ℂ) * χ i + 0 := by rw [hsum, mul_zero]
      _ = ∑ i, ((p i - 1 / Q : ℝ) : ℂ) * χ i := add_zero _
  calc Complex.normSq (∑ i, (p i : ℂ) * χ i)
      = Complex.normSq (∑ i, ((p i - 1 / Q : ℝ) : ℂ) * χ i) := by rw [h_id]
    _ ≤ 4 * (1 - s ^ 2 / Q) := hmain
    _ = 4 * (1 - (∑ i, Real.sqrt (p i)) ^ 2 / (Fintype.card ι)) := by
        simp only [hs, hQ, hf]

/-! ## 四、平均版（定理 N 的 a-率必要性形式） -/

theorem necessity {κ ι : Type*} [Fintype κ] [Fintype ι]
    (p : κ → ι → ℝ) (hp0 : ∀ x i, 0 ≤ p x i) (hp1 : ∀ x, ∑ i, p x i = 1)
    (χ : ι → ℂ) (hχ : ∀ i, Complex.normSq (χ i) = 1) (hsum : ∑ i, χ i = 0)
    (P rho : ℝ)
    (hP : P = (1 / (Fintype.card κ : ℝ)) *
      ∑ x, ((∑ i, Real.sqrt (p x i)) ^ 2) / (Fintype.card ι))
    (hrho : rho = (1 / (Fintype.card κ : ℝ)) *
      ∑ x, Complex.normSq (∑ i, (p x i : ℂ) * χ i)) :
    rho ≤ 4 * (1 - P) := by
  classical
  rw [hrho, hP]
  rcases eq_or_ne (Fintype.card κ) 0 with h0 | h0
  · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hKpos : (0:ℝ) < (Fintype.card κ : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    set a : κ → ℝ := fun x => ((∑ i, Real.sqrt (p x i)) ^ 2) / (Fintype.card ι) with ha
    have hterm : ∀ x, Complex.normSq (∑ i, (p x i : ℂ) * χ i) ≤ 4 * (1 - a x) :=
      fun x => stability (p x) (hp0 x) (hp1 x) χ hχ hsum
    have hsum_le : ∑ x, Complex.normSq (∑ i, (p x i : ℂ) * χ i) ≤ ∑ x, 4 * (1 - a x) :=
      Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset κ)) => hterm x)
    have hpos : (0:ℝ) ≤ 1 / (Fintype.card κ : ℝ) :=
      le_of_lt (one_div_pos.mpr hKpos)
    have hstep : (1 / (Fintype.card κ : ℝ)) *
          ∑ x, Complex.normSq (∑ i, (p x i : ℂ) * χ i)
        ≤ (1 / (Fintype.card κ : ℝ)) * ∑ x, 4 * (1 - a x) :=
      mul_le_mul_of_nonneg_left hsum_le hpos
    have hexp : ∑ x, 4 * (1 - a x) = 4 * ((Fintype.card κ : ℝ) - ∑ x, a x) := by
      have h1 : ∑ x, 4 * (1 - a x) = 4 * ∑ x, (1 - a x) := by rw [Finset.mul_sum]
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have hfin : (1 / (Fintype.card κ : ℝ)) * ∑ x, 4 * (1 - a x)
        = 4 * (1 - (1 / (Fintype.card κ : ℝ)) * ∑ x, a x) := by
      rw [hexp]
      have hKne : (Fintype.card κ : ℝ) ≠ 0 := ne_of_gt hKpos
      field_simp
    linarith

end G3

#print axioms G3.stability
#print axioms G3.necessity
