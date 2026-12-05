module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

@[expose] public section

/-! OQ local candidate. A finite dyadic resolution is computed from
the public resource floor alone. It supports one bounded coarse stage;
no hidden t or observed record enters its precision or source budget. -/
set_option autoImplicit false
namespace Qatlib.CoarseStageScheduleCandidate

def threshold (f : ℚ) : ℕ := Nat.ceil ((65536 : ℚ)/f)
def bits (f : ℚ) : ℕ := Nat.clog 2 (threshold f)
def resolution (f : ℚ) : ℕ := 2^bits f
def radius (f ξ : ℚ) : ℚ := 32/(resolution f : ℚ)+ξ

theorem threshold_two (f : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16) : 2 ≤ threshold f := by
  have h := Nat.le_ceil ((65536 : ℚ)/f)
  change (65536 : ℚ)/f ≤ (threshold f : ℚ) at h
  by_contra hn
  have hn' : (threshold f : ℚ) ≤ 1 := by exact_mod_cast (show threshold f ≤ 1 by omega)
  have hx : (65536 : ℚ)/f ≤ 1 := h.trans hn'
  have hh := (div_le_iff₀ hf).mp hx
  linarith

theorem resolution_two (f : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16) : 2 ≤ resolution f :=
  (threshold_two f hf hf1).trans (Nat.le_pow_clog (by norm_num) (threshold f))

theorem resolution_lower (f : ℚ) : (65536 : ℚ)/f ≤ (resolution f : ℚ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog (by norm_num) (threshold f)))

theorem resolution_upper (f : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16) :
    (resolution f : ℚ) < 131072/f+2 := by
  have hB := threshold_two f hf hf1
  have hk : 0 < bits f := Nat.clog_pos (by norm_num) (by omega)
  have hp := Nat.pow_pred_clog_lt_self (by norm_num : 1 < (2 : ℕ)) (show 1 < threshold f by omega)
  have hnat : resolution f < 2*threshold f := by
    unfold resolution
    rw [← Nat.sub_add_cancel (show 1 ≤ bits f by omega),pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hp (by decide)
  have hn : (resolution f : ℚ) < 2*(threshold f : ℚ) := by exact_mod_cast hnat
  have hc : (threshold f : ℚ) < (65536 : ℚ)/f+1 := Nat.ceil_lt_add_one (by positivity)
  calc
    _ < 2*((65536 : ℚ)/f+1) := hn.trans (mul_lt_mul_of_pos_left hc (by norm_num))
    _ = _ := by ring

theorem scalar_precision (f : ℚ) :
    ((2 : ℝ)⁻¹)^bits f=1/(resolution f : ℝ) := by
  simp only [resolution,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]

theorem radius_bound (f ξ : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16) (hξ : ξ ≤ f/4096) :
    radius f ξ ≤ f/1024 := by
  have hM : (0 : ℚ) < resolution f := by exact_mod_cast (show 0 < resolution f from lt_of_lt_of_le (by decide) (resolution_two f hf hf1))
  have hscale := (div_le_iff₀ hf).mp (resolution_lower f)
  have hq : (32 : ℚ)/(resolution f : ℚ) ≤ f/2048 := by
    apply (div_le_iff₀ hM).mpr
    nlinarith
  unfold radius
  linarith

theorem physical_small (f ξ : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16) (hξ : ξ ≤ f/4096)
    (ω t : ℝ) (ht : 2*(f : ℝ) ≤ t) (hlo : (127/128 : ℝ)*t ≤ ω) :
    (radius f ξ : ℝ) ≤ ω/1024 := by
  have hr : (radius f ξ : ℝ) ≤ (f : ℝ)/1024 := by exact_mod_cast radius_bound f ξ hf hf1 hξ
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  linarith

#print axioms threshold_two
#print axioms resolution_two
#print axioms resolution_lower
#print axioms resolution_upper
#print axioms scalar_precision
#print axioms radius_bound
#print axioms physical_small
end Qatlib.CoarseStageScheduleCandidate
