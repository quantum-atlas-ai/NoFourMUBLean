module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterTube
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Local real-analytic side solutions at the certified roots of the first seed
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.SideGerm

open Matrix Metric Filter
open scoped Topology ContDiff
open QatlibOpenQuestions.MUB6.SeedSide
open Center Center.Seed0 Trig.Seed0

abbrev Parameter := Fin 4 → ℝ
noncomputable def joint (v : Parameter × Space) := equations v.1 v.2

theorem joint_contDiff : ContDiff ℝ ω joint := by
  apply contDiff_pi.mpr
  intro i
  unfold joint equations
  by_cases h : i.val < 3
  · simp only [h,ite_true]
    fun_prop
  · simp only [h,ite_false]
    fun_prop

private theorem jac_invertible (c : Side) (hc : c.check=true) (θ : Parameter) (p z : Space)
    (f : ∀ k, (c.f k).Contains (c.df*equations θ p k))
    (j : ∀ k t, (c.j k t).Contains (c.dj*derivativeEntries z k t)) :
    (jacobian z).IsInvertible := by
  obtain ⟨_,_,hq,_,_,_,row⟩ := c.bounds hc _ _ f j
  have inj : Function.Injective (jacobian z) := by
    intro u v eq
    let x := u-v
    let e := (1:Matrix (Fin 6) (Fin 6) ℝ)-c.Y*derivativeEntries z
    have base : derivativeEntries z*ᵥx = 0 := by
      rw [derivativeEntries,LinearMap.toMatrix'_mulVec]
      change jacobian z (u-v) = 0
      rw [map_sub,eq,sub_self]
    have fix : e*ᵥx=x := by
      dsimp only [e]
      rw [Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,base,Matrix.mulVec_zero,sub_zero]
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
    have m : |x k|≤c.q*|x k| := by
      calc
        _ = |(e*ᵥx) k| := by rw [fix]
        _ ≤ ∑ i, |e k i*x i| := by
          change |∑ i, e k i*x i| ≤ _
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |e k i| * |x k| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hk i (Finset.mem_univ i)) (abs_nonneg _)
        _ = _ := (Finset.sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (row k) (abs_nonneg _)
    have z0 : |x k|=0 := by nlinarith only [abs_nonneg (x k),hq,m]
    have eq0 : x=0 := by
      funext i
      exact abs_eq_zero.mp (le_antisymm ((hk i (Finset.mem_univ i)).trans_eq z0) (abs_nonneg _))
    exact sub_eq_zero.mp eq0
  have surj : Function.Surjective (jacobian z).toLinearMap :=
    LinearMap.injective_iff_surjective.mp (show Function.Injective (jacobian z).toLinearMap from inj)
  let g := LinearEquiv.ofBijective (jacobian z).toLinearMap ⟨inj,surj⟩
  refine ⟨g.toContinuousLinearEquiv,?_⟩
  ext i
  rfl

theorem analytic_side_at (θ : Parameter) (z : Space) (hz : equations θ z=0) (inv : (jacobian z).IsInvertible) :
    ∃ f : Parameter→Space, f θ=z ∧ AnalyticAt ℝ f θ ∧ (∀ᶠ v in 𝓝 θ, equations v (f v)=0) := by
  have cd : ContDiffAt ℝ ω joint (θ,z) := joint_contDiff.contDiffAt
  have ne : (ω:ℕ∞ω)≠0 := by decide
  have both := (cd.differentiableAt ne).hasFDerivAt
  have partialD : fderiv ℝ joint (θ,z) ∘L ContinuousLinearMap.inr ℝ Parameter Space = jacobian z :=
    (both.comp z (hasFDerivAt_prodMk_right θ z)).unique (hasFDerivAt_equations θ z)
  have invert : (fderiv ℝ joint (θ,z) ∘L ContinuousLinearMap.inr ℝ Parameter Space).IsInvertible :=
    partialD.symm ▸ inv
  refine ⟨cd.implicitFunction ne invert,cd.implicitFunction_apply_self ne invert,
    (cd.contDiffAt_implicitFunction ne invert).analyticAt,?_⟩
  simpa only [joint,hz] using cd.eventually_apply_implicitFunction ne invert

theorem center_side_germs (v : Bool) :
    let c := if v then vertical else horizontal
    let θ := rationalPoint (if v then verticalTheta else horizontalTheta)
    let p := rationalPoint (if v then verticalCenter else horizontalCenter)
    ∃ z : Space, z∈closedBall p c.ε ∧ equations θ z=0 ∧
      ∃ f : Parameter→Space, f θ=z ∧ AnalyticAt ℝ f θ ∧ (∀ᶠ y in 𝓝 θ, equations y (f y)=0) := by
  cases v
  · obtain ⟨z,⟨hb,fz⟩,_⟩ := center_sides_have_unique_zero false
    exact ⟨z,hb,fz,analytic_side_at _ _ fz (jac_invertible horizontal horizontal_checks _ _ z
      horizontal_residual (horizontal_tube z hb))⟩
  · obtain ⟨z,⟨hb,fz⟩,_⟩ := center_sides_have_unique_zero true
    exact ⟨z,hb,fz,analytic_side_at _ _ fz (jac_invertible vertical vertical_checks _ _ z
      vertical_residual (vertical_tube z hb))⟩

def tight (c : Side) : Side := {c with epsDen := c.epsDen*2}

private theorem tight_radius (c : Side) : (tight c).ε = c.ε/2 := by
  simp [tight,Side.ε,div_eq_mul_inv,_root_.mul_inv_rev,mul_comm]

/-- The unique side solution through the strict interior of a checked source box varies analytically. -/
theorem germ_in_tube (c : Side) (hc : c.check=true) (ht : (tight c).check=true)
    (θ : Parameter) (p : Space) (f : ∀ k, (c.f k).Contains (c.df*equations θ p k))
    (j : ∀ z∈closedBall p c.ε, ∀ k t, (c.j k t).Contains (c.dj*derivativeEntries z k t)) :
    ∃ s : Parameter→Space, AnalyticAt ℝ s θ ∧ s θ∈ball p c.ε ∧ equations θ (s θ)=0 ∧
      ∀ᶠ v in 𝓝 θ, s v∈ball p c.ε ∧ equations v (s v)=0 := by
  have rad : 0<c.ε := by
    have t := hc
    simp only [Side.check,decide_eq_true_eq] at t
    exact one_div_pos.mpr (by exact_mod_cast t.2.2.2.2.2.1)
  have ltR : (tight c).ε<c.ε := by rw [tight_radius]; linarith
  obtain ⟨z,⟨hb,hz⟩,_⟩ := unique_zero_of_side_intervals (tight c) ht θ p f
    (fun z hz => j z (closedBall_subset_closedBall ltR.le hz))
  have inside : z∈ball p c.ε := (mem_closedBall.mp hb).trans_lt ltR
  obtain ⟨s,hs,as,es⟩ := analytic_side_at θ z hz (jac_invertible c hc θ p z f (j z (ball_subset_closedBall inside)))
  have inOpen : s θ∈ball p c.ε := hs ▸ inside
  have hm : ∀ᶠ y in 𝓝 θ, s y∈ball p c.ε := as.continuousAt.tendsto (isOpen_ball.mem_nhds inOpen)
  exact ⟨s,as,inOpen,hs ▸ hz,hm.and es⟩

/-- A single analytic choice through the actual strict interior root stays in the original side tube. -/
theorem center_analytic_tubes (v : Bool) :
    let c := if v then vertical else horizontal
    let θ := rationalPoint (if v then verticalTheta else horizontalTheta)
    let p := rationalPoint (if v then verticalCenter else horizontalCenter)
    ∃ s : Parameter→Space, AnalyticAt ℝ s θ ∧ s θ∈ball p c.ε ∧ equations θ (s θ)=0 ∧
      ∀ᶠ u in 𝓝 θ, s u∈ball p c.ε ∧ equations u (s u)=0 := by
  cases v
  · exact germ_in_tube horizontal horizontal_checks (by decide +kernel) _ _ horizontal_residual horizontal_tube
  · exact germ_in_tube vertical vertical_checks (by decide +kernel) _ _ vertical_residual vertical_tube

end QatlibOpenQuestions.MUB6.SeedAtlas.SideGerm
