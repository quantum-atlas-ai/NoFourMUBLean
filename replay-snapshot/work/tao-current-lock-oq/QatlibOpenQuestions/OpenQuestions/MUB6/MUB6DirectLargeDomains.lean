module

public import QatlibOpenQuestions.OpenQuestions.MUB6.MUB6DirectSemantics
public import Qatlib.Foundations.PureStateMath.Qubit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UnbiasedBases.ExclusionCheck
open Qatlib.Papers.MUBCompletion26.Completion.MUB6DirectCenters

namespace Qatlib.MUB6Phase.Exact

/-- Radius of the actual LARGE domains used by the source's coverage leaves. -/
def largeRadius : ℚ := 70368744178 / grid

def InLargeDomain (a : Fin 48) (θ : Fin 5 → ℝ) : Prop :=
  ∀ j, |θ j - (center a j : ℝ)| ≤ (largeRadius : ℝ)

theorem large_budget :
    10*largeRadius + 5/100000000 + 1/50 ≤ enclosureError+1/20 := by
  norm_num [largeRadius,enclosureError,smallRadius,grid]

/-- The SAME exact center certificate also separates every pair in larger closed domains. -/
theorem checked_large_raw_gap (a b : Fin 48) (hp : PairPass a b)
    (α β : Fin 5 → ℝ) (hα : InLargeDomain a α) (hβ : InLargeDomain b β) :
    (1 : ℝ)/50 < ‖Qatlib.Foundations.PureStateMath.Inner (phaseVector α) (phaseVector β)‖ := by
  have h := pair_enclosure α β (fun j => (center a j : ℝ))
    (fun j => (center b j : ℝ)) (fun _ => (largeRadius : ℝ))
    (fun _ => (largeRadius : ℝ)) hα hβ (center_difference_bound a b)
  have he : ‖Qatlib.Foundations.PureStateMath.Inner (phaseVector α) (phaseVector β) -
      polynomialOverlap (fun j => (center a j : ℝ)) (fun j => (center b j : ℝ))‖ ≤
      10*(largeRadius : ℝ)+5/100000000 := by
    convert h using 1
    simp
    ring
  have hg := polynomial_norm_gap a b hp
  have ht := norm_sub_norm_le
    (polynomialOverlap (fun j => (center a j : ℝ)) (fun j => (center b j : ℝ)))
    (Qatlib.Foundations.PureStateMath.Inner (phaseVector α) (phaseVector β))
  rw [norm_sub_rev] at ht
  have hbudget : 10*(largeRadius : ℝ)+5/100000000+1/50 ≤
      (enclosureError : ℝ)+1/20 := by
    simpa using (Rat.cast_mono (K := ℝ) large_budget)
  linarith

theorem checked_large_unit_gap (a b : Fin 48) (hp : PairPass a b)
    (α β : Fin 5 → ℝ) (hα : InLargeDomain a α) (hβ : InLargeDomain b β) :
    (1 : ℝ)/300 < ‖Qatlib.Foundations.PureStateMath.Inner (unitVector α) (unitVector β)‖ := by
  have h := checked_large_raw_gap a b hp α β hα hβ
  rw [unitVector_inner,norm_mul]
  norm_num
  linarith

theorem small_domain_subset_large (a : Fin 48) (θ : Fin 5 → ℝ)
    (h : InDomain a θ) : InLargeDomain a θ := by
  have hr : (smallRadius : ℝ) ≤ (largeRadius : ℝ) := by
    norm_num [smallRadius,largeRadius,grid]
  exact fun j => (h j).trans hr

end Qatlib.MUB6Phase.Exact
