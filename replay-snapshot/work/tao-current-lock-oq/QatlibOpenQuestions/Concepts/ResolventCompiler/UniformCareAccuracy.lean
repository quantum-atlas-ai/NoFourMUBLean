module

public import Mathlib.Tactic

@[expose] public section

/-! OQ local candidate. A public square-root floor gives one CARE
accuracy allocation at the original f^(3/2) source-precision scale. -/
set_option autoImplicit false
namespace Qatlib.UniformCareAccuracyCandidate

theorem budget (f h c θ e ξ τ : ℝ)
    (hf : 0 < f) (hh : 0 < h) (hh1 : h ≤ 1/4) (hhf : h^2 ≤ f)
    (hc : 0 < c) (hfc : f ≤ c^2) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (he : e ≤ θ*h/1024) (hξ : ξ ≤ θ*f*h/(2^25)) (hτ : τ ≤ θ*f/1024) :
    6*e/c+96*ξ/c^3+18*τ/c^2 ≤ θ/32 ∧ e ≤ 1/12 ∧ 3*e/c < 1 ∧ ξ ≤ f/4096 := by
  have hhc : h ≤ c := by nlinarith
  have hec : e/c ≤ θ/1024 := by
    apply (div_le_iff₀ hc).mpr
    nlinarith [mul_le_mul_of_nonneg_left hhc hθ]
  have hτc : τ/c^2 ≤ θ/1024 := by
    apply (div_le_iff₀ (sq_pos_of_pos hc)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hfc hθ]
  have hfh : f*h ≤ c^3 := by
    calc
      _ ≤ c^2*h := mul_le_mul_of_nonneg_right hfc hh.le
      _ ≤ c^2*c := mul_le_mul_of_nonneg_left hhc (sq_nonneg c)
      _ = c^3 := by ring
  have hξc : ξ/c^3 ≤ θ/(2^25) := by
    apply (div_le_iff₀ (pow_pos hc 3)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hfh hθ]
  have hθh : θ*h ≤ 1/4 := by
    nlinarith [mul_le_mul_of_nonneg_right hθ1 hh.le]
  refine ⟨?_,by nlinarith,?_,?_⟩
  · calc
      _ = 6*(e/c)+96*(ξ/c^3)+18*(τ/c^2) := by ring
      _ ≤ θ/32 := by linarith only [hec,hτc,hξc,hθ]
  · rw [mul_div_assoc]
    linarith only [hec,hθ1]
  · nlinarith [mul_le_mul_of_nonneg_left hθh hf.le]

#print axioms budget

theorem accepted_output_budget (θ η ζ δ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hη : η ≤ θ/32) (hζ : ζ ≤ θ/128) (hδ : δ ≤ θ/128) :
    ζ+δ < 1 ∧ 1-θ/64 ≤ 1-ζ-δ ∧ η+ζ/(1-ζ-δ) ≤ θ/16 := by
  have hd : (63/64 : ℝ) ≤ 1-ζ-δ := by linarith
  have hdp : 0 < 1-ζ-δ := lt_of_lt_of_le (by norm_num) hd
  have hz : ζ/(1-ζ-δ) ≤ θ/126 := by
    calc
      _ ≤ (θ/128)/(1-ζ-δ) := div_le_div_of_nonneg_right hζ hdp.le
      _ ≤ (θ/128)/(63/64) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
      _ = θ/126 := by ring
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms accepted_output_budget
end Qatlib.UniformCareAccuracyCandidate
