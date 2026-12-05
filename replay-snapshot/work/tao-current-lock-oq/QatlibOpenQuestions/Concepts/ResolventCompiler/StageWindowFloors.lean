module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.PublicAmplificationWindow

@[expose] public section

/-! OQ local candidate. Fixed rational amplitude floors for the middle
and last coherent CARE stages. Earlier record probabilities appear only
in proof premises, never in the public window producer. -/
set_option autoImplicit false
namespace Qatlib.StageWindowFloorsCandidate

def middleFloor (J : ℕ) : ℚ := 1/(48*J)
def finalFloor (c : ℚ) : ℚ := c/3

theorem middle_floor (J : ℕ) (hJ : 0 < J) (α p r : ℝ) (hα : 0 < α) (hαJ : α ≤ 4*J)
    (hp : 1/8 ≤ p) (hr : p/(16*α^2) ≤ r) :
    0 < middleFloor J ∧ middleFloor J ≤ 1 ∧ (middleFloor J : ℝ)^2 ≤ r := by
  have hJQ : (1 : ℚ) ≤ J := by exact_mod_cast hJ
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have ha : 0 < middleFloor J := by unfold middleFloor; positivity
  have ha1 : middleFloor J ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℚ) < 48*J)).mpr
    linarith
  refine ⟨ha,ha1,?_⟩
  have hsq := pow_le_pow_left₀ hα.le hαJ 2
  have hd : 128*α^2 ≤ (48*(J : ℝ))^2 := by nlinarith
  have hinv : 1/((48*(J : ℝ))^2) ≤ 1/(128*α^2) :=
    one_div_le_one_div_of_le (by positivity) hd
  have he : (1 : ℝ)/(128*α^2)=(1/8)/(16*α^2) := by ring
  have hm := div_le_div_of_nonneg_right hp (show 0 ≤ 16*α^2 by positivity)
  have hall := hinv.trans ((he.le.trans hm).trans hr)
  simpa only [middleFloor,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,
    div_pow,one_pow] using hall

theorem final_floor (c : ℚ) (hc : 0 < c) (hc1 : c ≤ 1) (p r : ℝ)
    (hp : 1/8 ≤ p) (hr : (c : ℝ)^2*p ≤ r) :
    0 < finalFloor c ∧ finalFloor c ≤ 1 ∧ (finalFloor c : ℝ)^2 ≤ r := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨by unfold finalFloor; positivity,by unfold finalFloor; linarith,?_⟩
  have hm := mul_le_mul_of_nonneg_left hp (sq_nonneg (c : ℝ))
  simp only [finalFloor,Rat.cast_div,Rat.cast_ofNat]
  nlinarith [sq_nonneg (c : ℝ)]

theorem middle_window (J : ℕ) (hJ : 0 < J) :
    96*(J : ℚ) ≤ (PublicAmplificationWindowCandidate.size (middleFloor J) : ℚ) ∧
      (PublicAmplificationWindowCandidate.size (middleFloor J) : ℚ) < 192*(J : ℚ) := by
  have hJQ : (1 : ℚ) ≤ J := by exact_mod_cast hJ
  have ha : 0 < middleFloor J := by unfold middleFloor; positivity
  have ha1 : middleFloor J ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℚ) < 48*J)).mpr
    linarith
  have h := (PublicAmplificationWindowCandidate.size_bounds _ ha ha1).2
  have h2 : 2/middleFloor J=96*(J : ℚ) := by simp [middleFloor,div_eq_mul_inv]; ring
  have h4 : 4/middleFloor J=192*(J : ℚ) := by simp [middleFloor,div_eq_mul_inv]; ring
  rwa [h2,h4] at h

theorem final_window (c : ℚ) (hc : 0 < c) (hc1 : c ≤ 1) :
    6/c ≤ (PublicAmplificationWindowCandidate.size (finalFloor c) : ℚ) ∧
      (PublicAmplificationWindowCandidate.size (finalFloor c) : ℚ) < 12/c := by
  have ha : 0 < finalFloor c := by unfold finalFloor; positivity
  have ha1 : finalFloor c ≤ 1 := by unfold finalFloor; linarith
  have h := (PublicAmplificationWindowCandidate.size_bounds _ ha ha1).2
  have h2 : 2/finalFloor c=6/c := by unfold finalFloor; field_simp; ring
  have h4 : 4/finalFloor c=12/c := by unfold finalFloor; field_simp; ring
  rwa [h2,h4] at h

#print axioms middle_floor
#print axioms final_floor
#print axioms middle_window
#print axioms final_window
end Qatlib.StageWindowFloorsCandidate
