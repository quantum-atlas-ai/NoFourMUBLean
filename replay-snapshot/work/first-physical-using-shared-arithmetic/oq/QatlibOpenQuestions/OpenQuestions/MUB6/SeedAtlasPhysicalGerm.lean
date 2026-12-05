module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSideGerm
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCompletionGram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-!
# The two analytic sides of the first center over one common parameter neighborhood
oq_supports: mub6
-/

@[expose] public section

open Metric Matrix Filter
open scoped Topology ContDiff

namespace QatlibOpenQuestions.MUB6.SeedAtlas.SideGerm

open QatlibOpenQuestions.MUB6.SeedSide
open Center Center.Seed0 Neighborhood Orientation SideGram

noncomputable def sourceTheta : Parameter := rationalPoint horizontalTheta

theorem transposes_at_center : transposeSeed sourceTheta = rationalPoint verticalTheta := by
  have h : ∀ k, transposeSeed horizontalTheta k=verticalTheta k := by decide +kernel
  have c : transposeSeed sourceTheta = rationalPoint (transposeSeed horizontalTheta) := by
    funext i; fin_cases i <;> rfl
  rw [c,funext h]

private theorem transpose_smooth : ContDiff ℝ ω (transposeSeed (R:=ℝ)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ω (fun x : Parameter => x 0); fun_prop
  · change ContDiff ℝ ω (fun x : Parameter => x 2); fun_prop
  · change ContDiff ℝ ω (fun x : Parameter => x 1); fun_prop
  · change ContDiff ℝ ω (fun x : Parameter => x 3); fun_prop

/-- Both sides vary analytically on the same four-dimensional source chart, satisfy the
original systems and signatures, and determine a completion with both full Gram identities. -/
theorem first_local_branches_anchored :
    ∃ h v : Parameter→Space, AnalyticAt ℝ h sourceTheta ∧ AnalyticAt ℝ v sourceTheta ∧
      h sourceTheta∈closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v sourceTheta∈closedBall (rationalPoint verticalCenter) vertical.ε ∧
      ∀ᶠ θ in 𝓝 sourceTheta, equations θ (h θ)=0 ∧ equations (transposeSeed θ) (v θ)=0 ∧
        (B (h θ)).det≠0 ∧ (C (v θ)).det≠0 ∧
        0 < (signature (B (h θ))).im ∧ (signature (B (v θ))).im < 0 ∧
        (let m := ForcedCompletion.Seed0.joinBlocks (E θ) (B (h θ)) (C (v θ))
          (ForcedCompletion.forced (B (h θ)) (C (v θ)) (E θ))
         m*mᴴ=(6:ℂ) • 1 ∧ mᴴ*m=(6:ℂ) • 1) := by
  obtain ⟨h,ha,h0,_,he⟩ := center_analytic_tubes false
  obtain ⟨v,va,v0,_,ve⟩ := center_analytic_tubes true
  have ta := transpose_smooth.contDiffAt (x:=sourceTheta) |>.analyticAt
  have vap : AnalyticAt ℝ v (transposeSeed sourceTheta) := by rw [transposes_at_center]; exact va
  have vt : Tendsto (transposeSeed (R:=ℝ)) (𝓝 sourceTheta) (𝓝 (rationalPoint verticalTheta)) := by
    rw [← transposes_at_center]
    exact ta.continuousAt.tendsto
  refine ⟨h,v ∘ transposeSeed,ha,vap.comp ta,ball_subset_closedBall h0,?_,?_⟩
  · change v (transposeSeed sourceTheta) ∈ _
    rw [transposes_at_center]
    exact ball_subset_closedBall v0
  filter_upwards [he,vt ve] with θ hh vv
  dsimp only [Function.comp_apply]
  obtain ⟨hD,hsign⟩ := Orientation.Seed0.horizontal_orientation _ (ball_subset_closedBall hh.1)
  obtain ⟨_,vsign⟩ := Orientation.Seed0.vertical_orientation _ (ball_subset_closedBall vv.1)
  have vD := Orientation.Seed0.vertical_completion_block_nonsingular _ (ball_subset_closedBall vv.1)
  exact ⟨hh.2,vv.2,hD,vD,hsign,vsign,ForcedCompletion.joined_gram _ _ _
    (eq_sub_of_add_eq (horizontal_gram hh.2)) (eq_sub_of_add_eq (vertical_gram vv.2))
    (isUnit_iff_ne_zero.mpr hD) (isUnit_iff_ne_zero.mpr vD)⟩

theorem first_local_branches :
    ∃ h v : Parameter→Space, AnalyticAt ℝ h sourceTheta ∧ AnalyticAt ℝ v sourceTheta ∧
      ∀ᶠ θ in 𝓝 sourceTheta, equations θ (h θ)=0 ∧ equations (transposeSeed θ) (v θ)=0 ∧
        (B (h θ)).det≠0 ∧ (C (v θ)).det≠0 ∧
        0 < (signature (B (h θ))).im ∧ (signature (B (v θ))).im < 0 ∧
        (let m := ForcedCompletion.Seed0.joinBlocks (E θ) (B (h θ)) (C (v θ))
          (ForcedCompletion.forced (B (h θ)) (C (v θ)) (E θ))
         m*mᴴ=(6:ℂ) • 1 ∧ mᴴ*m=(6:ℂ) • 1) := by
  obtain ⟨h,v,ha,va,_,_,spec⟩ := first_local_branches_anchored
  exact ⟨h,v,ha,va,spec⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.SideGerm
