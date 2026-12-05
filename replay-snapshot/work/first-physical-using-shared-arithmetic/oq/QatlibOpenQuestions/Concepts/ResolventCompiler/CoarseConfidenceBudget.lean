module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! OQ local candidate. A public rational budget selects finite
confidence for the bad-record price contribution. Using B+1 also
controls the probability itself, including the zero-price boundary. -/
set_option autoImplicit false
namespace Qatlib.CoarseConfidenceBudgetCandidate

def bits (B : ℕ) (ε : ℚ) : ℕ := Nat.clog 2 (Nat.ceil (2*(B : ℚ)/(5*ε)))

def precision (ε : ℚ) : ℕ := Nat.clog 2 (Nat.ceil ε⁻¹)

theorem precision_budget (ε : ℚ) (hε : 0 < ε) :
    ((2 : ℝ)^precision ε)⁻¹ ≤ (ε : ℝ) := by
  have hceil : ε⁻¹ ≤ (Nat.ceil ε⁻¹ : ℚ) := Nat.le_ceil _
  have hpow : Nat.ceil ε⁻¹ ≤ (2 : ℕ)^precision ε := Nat.le_pow_clog (by norm_num : 1 < 2) _
  have hbQ : ε⁻¹ ≤ ((2 : ℕ)^precision ε : ℚ) := hceil.trans (by exact_mod_cast hpow)
  have hb : (ε : ℝ)⁻¹ ≤ (2 : ℝ)^precision ε := by exact_mod_cast hbQ
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have hm := (inv_le_iff_one_le_mul₀ hεR).mp hb
  apply (inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < (2 : ℝ)^precision ε)).mpr
  nlinarith only [hm]

theorem cost_budget (B : ℕ) (ε : ℚ) (hε : 0 < ε) :
    (2/5 : ℝ)*((2 : ℝ)^bits B ε)⁻¹*B ≤ (ε : ℝ) := by
  have hceil : 2*(B : ℚ)/(5*ε) ≤ (Nat.ceil (2*(B : ℚ)/(5*ε)) : ℚ) := Nat.le_ceil _
  have hpow : Nat.ceil (2*(B : ℚ)/(5*ε)) ≤ (2 : ℕ)^bits B ε :=
    Nat.le_pow_clog (by norm_num : 1 < 2) _
  have hbQ : 2*(B : ℚ)/(5*ε) ≤ ((2 : ℕ)^bits B ε : ℚ) := hceil.trans (by exact_mod_cast hpow)
  have hb : 2*(B : ℝ)/(5*(ε : ℝ)) ≤ (2 : ℝ)^bits B ε := by exact_mod_cast hbQ
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  have hm := (div_le_iff₀ (by positivity : (0 : ℝ) < 5*(ε : ℝ))).mp hb
  have hp : (0 : ℝ) < (2 : ℝ)^bits B ε := by positivity
  apply (le_of_mul_le_mul_right ?_ hp)
  field_simp
  nlinarith

theorem probability_and_cost (B : ℕ) (ε : ℚ) (hε : 0 < ε) :
    let s := bits (B+1) ε
    (2/5 : ℝ)*((2 : ℝ)^s)⁻¹ ≤ (ε : ℝ) ∧
      (2/5 : ℝ)*((2 : ℝ)^s)⁻¹*B ≤ (ε : ℝ) := by
  dsimp only
  have h := cost_budget (B+1) ε hε
  have hp : 0 ≤ (2/5 : ℝ)*((2 : ℝ)^bits (B+1) ε)⁻¹ := by positivity
  push_cast at h
  constructor <;> nlinarith

#print axioms cost_budget
#print axioms probability_and_cost
#print axioms precision_budget
end Qatlib.CoarseConfidenceBudgetCandidate
