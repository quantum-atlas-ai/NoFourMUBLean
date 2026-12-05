module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalChebyshevData

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
/-!
OQ source-PR candidate. Error bounds for the literal integer-cutoff family,
using the pinned full Chebyshev expansion and proved binomial tail. No
real-ceiling cutoff theorem is silently applied to different parameters.
-/
set_option autoImplicit false
namespace Qatlib.ReciprocalIntegerErrorCandidate
open Polynomial ReciprocalChebyshevDataCandidate
open scoped BigOperators

theorem coefficient_zero (b j : ℕ) (hj : b ≤ j) : coefficient b j=0 := by
  have he : Finset.Ico (j+1) (b+1)=∅ := Finset.Ico_eq_empty_of_le (by omega)
  simp [coefficient,weight,he]

theorem coefficient_tail (b J j : ℕ) (hb : 0 < b) (hj : J ≤ j+1) :
    |(coefficient b j : ℝ)| ≤ 4*Real.exp (-((J : ℝ)^2)/(b : ℝ)) := by
  have ha : |(coefficient b j : ℝ)|=(weight b j : ℝ) := by
    exact_mod_cast coefficient_abs b j
  rw [ha]
  have hw : (weight b j : ℝ)=
      4*(∑ i ∈ Finset.Ico (j+1) (b+1), ((2*b).choose (b+i) : ℝ)/(2 : ℝ)^(2*b)) := by
    unfold weight
    push_cast
    rw [← Finset.sum_div]
    ring
  rw [hw]
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 4)
  apply (nearOptimalReciprocal_binomial_tail b (j+1) hb).trans
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg b)
  have hjr : (J : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast hj
  nlinarith [mul_self_le_mul_self (Nat.cast_nonneg J : (0 : ℝ) ≤ J) hjr]

theorem truncation_error (b J : ℕ) (hb : 0 < b) (x : ℝ)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(polynomial b J).eval x-(Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalPolynomial b).eval x| ≤
      4*(b : ℝ)*Real.exp (-((J : ℝ)^2)/(b : ℝ)) := by
  let f : ℕ → ℝ := fun j => (coefficient b j : ℝ)*(Chebyshev.T ℝ ((2*j+1 : ℕ) : ℤ)).eval x
  have hg : (polynomial b J).eval x=∑ j ∈ Finset.range (J+1), f j := by
    simp only [polynomial,eval_finsetSum,eval_mul,eval_C]
    rfl
  have hf : (Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalPolynomial b).eval x=∑ j ∈ Finset.range b, f j := by
    rw [← nearOptimalReciprocal_full_expansion]
    simp only [eval_finsetSum,eval_mul,eval_C]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f,coefficient,weight]
    push_cast
    ring
  rw [hg,hf]
  by_cases hJ : J+1 ≤ b
  · have hs := Finset.sum_range_add_sum_Ico f hJ
    have he : (∑ j ∈ Finset.range (J+1), f j)-(∑ j ∈ Finset.range b, f j)=
        -(∑ j ∈ Finset.Ico (J+1) b, f j) := by linarith
    rw [he,abs_neg]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j ∈ Finset.Ico (J+1) b, 4*Real.exp (-((J : ℝ)^2)/(b : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have ht : |(Chebyshev.T ℝ ((2*j+1 : ℕ) : ℤ)).eval x| ≤ 1 := by
          rw [← Real.cos_arccos hx.1 hx.2,Chebyshev.T_real_cos]
          exact Real.abs_cos_le_one _
        dsimp [f]
        rw [abs_mul]
        simpa only [mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using mul_le_mul
          (coefficient_tail b J j hb (by have := (Finset.mem_Ico.mp hj).1; omega)) ht
          (abs_nonneg _) (by positivity : 0 ≤ 4*Real.exp (-((J : ℝ)^2)/(b : ℝ)))
      _ ≤ _ := by
        simp only [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
        have hc : ((b-(J+1) : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b (J+1)
        nlinarith [mul_le_mul_of_nonneg_right hc
          (by positivity : 0 ≤ 4*Real.exp (-((J : ℝ)^2)/(b : ℝ)))]
  · have hs := Finset.sum_range_add_sum_Ico f (by omega : b ≤ J+1)
    have hz : ∑ j ∈ Finset.Ico b (J+1), f j=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [f,coefficient_zero b j (Finset.mem_Ico.mp hj).1,Rat.cast_zero,zero_mul]
    rw [hz,add_zero] at hs
    rw [← hs,sub_self,abs_zero]
    positivity

theorem geometric_error (κ : ℝ) (hκ : 1 ≤ κ) (b : ℕ) (x : ℝ)
    (hx : |x| ∈ Set.Icc κ⁻¹ 1) :
    |(Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalPolynomial b).eval x-x⁻¹| ≤ κ*Real.exp (-((b : ℝ)/κ^2)) := by
  have hκ0 : 0 < κ := by linarith
  have hi : 0 < κ⁻¹ := inv_pos.mpr hκ0
  have hi1 : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκ
  have hp : (1-κ⁻¹^2)^b ≤ Real.exp (-((b : ℝ)/κ^2)) := by
    calc
      _ ≤ (Real.exp (-κ⁻¹^2))^b := pow_le_pow_left₀ (by nlinarith)
        (by linarith [Real.add_one_le_exp (-κ⁻¹^2)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have he (y : ℝ) (hy : y ∈ Set.Icc κ⁻¹ 1) :
      |(Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalPolynomial b).eval y-y⁻¹| ≤ κ*Real.exp (-((b : ℝ)/κ^2)) := by
    apply (Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalPolynomial_error_le b hi hy).trans
    change (1-κ⁻¹^2)^b/κ⁻¹ ≤ _
    rw [div_eq_mul_inv,inv_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left hp hκ0.le
  rcases le_total 0 x with hx0 | hx0
  · exact he x (by simpa only [abs_of_nonneg hx0] using hx)
  · have hn := he (-x) (by simpa only [abs_of_nonpos hx0] using hx)
    rwa [Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalPolynomial_eval_neg,inv_neg,neg_sub_neg,abs_sub_comm] at hn

theorem nat_exp_dyadic (a N p : ℕ) (ha : a*2^p ≤ 2^N) :
    (a : ℝ)*Real.exp (-(N : ℝ)) ≤ ((2 : ℝ)^p)⁻¹ := by
  have he : (2 : ℝ)^N ≤ Real.exp (N : ℝ) := by
    calc
      _ ≤ (Real.exp 1)^N := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  have har : (a : ℝ)*(2 : ℝ)^p ≤ (2 : ℝ)^N := by exact_mod_cast ha
  rw [Real.exp_neg,mul_inv_le_iff₀ (Real.exp_pos _)]
  apply (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < 2^p)).2
  simpa only [mul_comm] using har.trans he

theorem cutoff_dyadic_budgets (κ p : ℕ) :
    κ*2^(p+2) ≤ 2^(4*lengthParameter κ p) ∧
      (16*κ^2*lengthParameter κ p)*2^(p+2) ≤ 2^(16*lengthParameter κ p) := by
  let s := Nat.clog 2 κ
  let L := lengthParameter κ p
  have hk : κ ≤ 2^s := Nat.le_pow_clog (by norm_num : 1 < 2) κ
  have hL : L ≤ 2^L := Nat.le_of_lt L.lt_two_pow_self
  have hbase : κ*2^(p+2) ≤ 2^(s+p+2) := by
    calc
      _ ≤ 2^s*2^(p+2) := Nat.mul_le_mul_right _ hk
      _ = _ := by rw [← pow_add]; congr 1
  have htail : (16*κ^2*L)*2^(p+2) ≤ 2^(4+2*s+L+p+2) := by
    calc
      _ ≤ (16*(2^s)^2*2^L)*2^(p+2) := by gcongr
      _ = _ := by
        rw [show 16=(2 : ℕ)^4 by norm_num,← pow_mul]
        simp only [← pow_add]
        congr 1
        omega
  constructor
  · apply hbase.trans
    exact Nat.pow_le_pow_right (by norm_num) (by dsimp [s,L,lengthParameter]; omega)
  · apply htail.trans
    exact Nat.pow_le_pow_right (by norm_num) (by dsimp [s,L,lengthParameter]; omega)

theorem integer_cutoff_error (κ p : ℕ) (hκ : 2 ≤ κ) (x : ℝ)
    (hx : |x| ∈ Set.Icc (κ : ℝ)⁻¹ 1) :
    |(polynomial (cutoffB κ p) (cutoffJ κ p)).eval x-x⁻¹| < ((2 : ℝ)^p)⁻¹ := by
  let L := lengthParameter κ p
  have hk : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hL : (0 : ℝ) < L := by
    exact_mod_cast (by have := (cutoff_basics κ p hκ).1; change 9 ≤ L at this; omega : 0 < L)
  have hb : 0 < cutoffB κ p := by have := (cutoff_basics κ p hκ).2.1; omega
  have heB : -((cutoffB κ p : ℝ)/(κ : ℝ)^2)=-(4*L : ℕ) := by
    unfold cutoffB
    push_cast
    dsimp [L]
    field_simp
  have heJ : -((cutoffJ κ p : ℝ)^2)/(cutoffB κ p : ℝ)=-(16*L : ℕ) := by
    unfold cutoffJ cutoffB
    push_cast
    change -((8*(κ : ℝ)*(L : ℝ))^2)/(4*(κ : ℝ)^2*(L : ℝ))=-(16*(L : ℝ))
    field_simp
    ring
  have hg := geometric_error (κ : ℝ) (by exact_mod_cast (by omega : 1 ≤ κ)) (cutoffB κ p) x hx
  rw [heB] at hg
  have ht := truncation_error (cutoffB κ p) (cutoffJ κ p) hb x (abs_le.mp hx.2)
  rw [heJ] at ht
  have hc : 4*(cutoffB κ p : ℝ)=((16*κ^2*L : ℕ) : ℝ) := by
    unfold cutoffB
    push_cast
    dsimp [L]
    ring
  rw [hc] at ht
  have hg' := hg.trans (nat_exp_dyadic κ (4*L) (p+2) (cutoff_dyadic_budgets κ p).1)
  have ht' := ht.trans (nat_exp_dyadic (16*κ^2*L) (16*L) (p+2) (cutoff_dyadic_budgets κ p).2)
  calc
    _ ≤ |(polynomial (cutoffB κ p) (cutoffJ κ p)).eval x-
        (Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalPolynomial (cutoffB κ p)).eval x|+
        |(Qatlib.Concepts.QsvtCore.LinearSystems.reciprocalPolynomial (cutoffB κ p)).eval x-x⁻¹| := abs_sub_le _ _ _
    _ ≤ ((2 : ℝ)^(p+2))⁻¹+((2 : ℝ)^(p+2))⁻¹ := add_le_add ht' hg'
    _ < _ := by
      rw [pow_add]
      norm_num
      field_simp
      norm_num

#print axioms truncation_error
#print axioms geometric_error
#print axioms integer_cutoff_error
end Qatlib.ReciprocalIntegerErrorCandidate
