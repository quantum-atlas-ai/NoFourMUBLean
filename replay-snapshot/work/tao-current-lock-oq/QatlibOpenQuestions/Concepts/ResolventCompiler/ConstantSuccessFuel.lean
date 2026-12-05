module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.ENNReal.Inv
public import Mathlib.Tactic

@[expose] public section

/-! OQ local candidate. A positive finite public attempt count makes
the failure tail of a 1/392-success retry at most the requested positive
tolerance. The extra one ensures positive fuel even at large tolerances. -/
set_option autoImplicit false
namespace Qatlib.ConstantSuccessFuelCandidate
open scoped ENNReal

noncomputable def fuel (δ : ℝ) : ℕ := Nat.ceil (392*Real.log δ⁻¹)+1

theorem positive (δ : ℝ) : 0 < fuel δ := Nat.zero_lt_succ _

theorem real_tail (δ : ℝ) (hδ : 0 < δ) : (391/392 : ℝ)^fuel δ ≤ δ := by
  have hc := Nat.le_ceil (392*Real.log δ⁻¹)
  have hf : 392*Real.log δ⁻¹ ≤ (fuel δ : ℝ) := by
    simp only [fuel,Nat.cast_add,Nat.cast_one]
    linarith
  have hq : (391/392 : ℝ) ≤ Real.exp (-1/392) := by
    have h := Real.add_one_le_exp (-1/392)
    linarith
  calc
    (391/392 : ℝ)^fuel δ ≤ (Real.exp (-1/392))^fuel δ := pow_le_pow_left₀ (by norm_num) hq _
    _=Real.exp ((fuel δ : ℝ)*(-1/392)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-Real.log δ⁻¹) := Real.exp_le_exp.mpr (by nlinarith)
    _=δ := by rw [Real.log_inv,neg_neg,Real.exp_log hδ]

theorem ennreal_tail (δ : ℝ) (hδ : 0 < δ) :
    (391/392 : ℝ≥0∞)^fuel δ ≤ ENNReal.ofReal δ := by
  have h := ENNReal.ofReal_le_ofReal (real_tail δ hδ)
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num)] at h
  norm_num at h ⊢
  exact h

def binaryFuel (r : ℕ) : ℕ := 392*(r+1)

theorem binary_positive (r : ℕ) : 0 < binaryFuel r := by unfold binaryFuel; positivity

theorem binary_real_tail (r : ℕ) : (391/392 : ℝ)^binaryFuel r ≤ ((2 : ℝ)^r)⁻¹ := by
  have hq : (391/392 : ℝ) ≤ Real.exp (-1/392) := by
    have h := Real.add_one_le_exp (-1/392)
    linarith
  have hblock : (391/392 : ℝ)^392 ≤ 1/2 := by
    calc
      _ ≤ (Real.exp (-1/392))^392 := pow_le_pow_left₀ (by norm_num) hq _
      _=Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 1/2 := by
        rw [Real.exp_neg]
        have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) he
  calc
    _=((391/392 : ℝ)^392)^(r+1) := by rw [binaryFuel,pow_mul]
    _ ≤ (1/2 : ℝ)^(r+1) := pow_le_pow_left₀ (by positivity) hblock _
    _ ≤ (1/2 : ℝ)^r := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) r]
    _=((2 : ℝ)^r)⁻¹ := by rw [one_div,inv_pow]

theorem binary_ennreal_tail (r : ℕ) :
    (391/392 : ℝ≥0∞)^binaryFuel r ≤ ENNReal.ofReal (((2 : ℝ)^r)⁻¹) := by
  have h := ENNReal.ofReal_le_ofReal (binary_real_tail r)
  rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_div_of_pos (by norm_num)] at h
  norm_num at h ⊢
  exact h

#print axioms positive
#print axioms real_tail
#print axioms ennreal_tail
#print axioms binary_positive
#print axioms binary_real_tail
#print axioms binary_ennreal_tail
end Qatlib.ConstantSuccessFuelCandidate
