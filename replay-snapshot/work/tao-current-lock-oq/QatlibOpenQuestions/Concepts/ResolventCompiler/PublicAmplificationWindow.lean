module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! OQ local candidate. A public rational amplitude floor computes a
power-of-two iteration window. The actual success probability and angle
occur only in the proof; a fixed 3/5 attenuation keeps the angle away
from pi/2 without requiring an unknown success-dependent parameter. -/
set_option autoImplicit false
namespace Qatlib.PublicAmplificationWindowCandidate

def bits (a : ℚ) : ℕ := Nat.clog 2 (Nat.ceil (2/a))
def size (a : ℚ) : ℕ := 2^bits a

theorem size_bounds (a : ℚ) (ha : 0 < a) (ha1 : a ≤ 1) :
    0 < size a ∧ 2/a ≤ (size a : ℚ) ∧ (size a : ℚ) < 4/a := by
  let n := Nat.ceil (2/a)
  have hceil : 2/a ≤ (n : ℚ) := Nat.le_ceil _
  have hn : 1 < n := by
    have htwo : (2 : ℚ) ≤ 2/a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast (show (1 : ℚ) < n by linarith)
  have hb : 0 < bits a := Nat.clog_pos (by norm_num) hn
  have hlo : 2/a ≤ (size a : ℚ) := hceil.trans (by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) n)
  have hpred : 2^(bits a).pred < n := Nat.pow_pred_clog_lt_self (by norm_num) hn
  have hpredQ : ((2^(bits a).pred : ℕ) : ℚ) < 2/a := Nat.lt_ceil.mp hpred
  have he : bits a=(bits a).pred+1 := (Nat.succ_pred_eq_of_pos hb).symm
  have hm : size a=2^(bits a).pred*2 := (congrArg (fun x : ℕ => 2^x) he).trans (pow_succ 2 _)
  have hmQ : (size a : ℚ)=((2^(bits a).pred : ℕ) : ℚ)*2 := by exact_mod_cast hm
  refine ⟨by dsimp only [size]; positivity,hlo,?_⟩
  rw [hmQ]
  calc
    _ < (2/a)*2 := mul_lt_mul_of_pos_right hpredQ (by norm_num)
    _ = 4/a := by ring

noncomputable def angle (p : ℝ) : ℝ := Real.arcsin ((3/5)*Real.sqrt p)

theorem attenuated_angle (p a : ℝ) (ha : 0 < a) (hp : a^2 ≤ p) (hp1 : p ≤ 1) :
    0 < angle p ∧ angle p < Real.pi/2 ∧ (Real.sin (angle p))^2=(9/25)*p ∧
      (24/25)*a ≤ Real.sin (2*angle p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (sq_pos_of_pos ha) hp
  have hs0 := Real.sqrt_pos.mpr hp0
  have hs1 : Real.sqrt p ≤ 1 := (Real.sqrt_le_one).mpr hp1
  have hsq := Real.sq_sqrt hp0.le
  have haS : a ≤ Real.sqrt p := by nlinarith
  have hsin : Real.sin (angle p)=(3/5)*Real.sqrt p := by
    exact Real.sin_arcsin (by linarith) (by linarith)
  have hcos : (4/5 : ℝ) ≤ Real.cos (angle p) := by
    rw [angle,Real.cos_arcsin]
    apply (Real.le_sqrt (by norm_num) (by nlinarith)).mpr
    nlinarith
  refine ⟨Real.arcsin_pos.mpr (by positivity),Real.arcsin_lt_pi_div_two.mpr (by linarith),?_,?_⟩
  · rw [hsin]
    nlinarith
  · rw [Real.sin_two_mul,hsin]
    have h := mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2*((3/5)*Real.sqrt p) by positivity)
    nlinarith

theorem window_budget (a : ℚ) (ha : 0 < a) (ha1 : a ≤ 1) (p : ℝ)
    (hp : (a : ℝ)^2 ≤ p) (hp1 : p ≤ 1) :
    0 < angle p ∧ angle p < Real.pi/2 ∧ (Real.sin (angle p))^2=(9/25)*p ∧
      1 ≤ (size a : ℝ)*Real.sin (2*angle p) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have h := attenuated_angle p (a : ℝ) haR hp hp1
  have hw := size_bounds a ha ha1
  have hs : 2/(a : ℝ) ≤ (size a : ℝ) := by exact_mod_cast hw.2.1
  have hs0 : (0 : ℝ) ≤ size a := by positivity
  have hmul : 2 ≤ (size a : ℝ)*(a : ℝ) := (div_le_iff₀ haR).mp hs
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  have hh := mul_le_mul_of_nonneg_left h.2.2.2 hs0
  nlinarith

#print axioms size_bounds
#print axioms attenuated_angle
#print axioms window_budget
end Qatlib.PublicAmplificationWindowCandidate
