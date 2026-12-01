module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasWholeBall
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analyticity of the unique projected branch and continuity up to the closed parameter boundary
oq_supports: mub6
-/

@[expose] public section

open Filter Metric Set
open scoped Topology ContDiff NNReal
namespace QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall

private theorem near_id_invertible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : E→L[ℝ]E) (small : ‖ContinuousLinearMap.id ℝ E - a‖<1) : a.IsInvertible := by
  have h : IsUnit (1-(1-a)) := isUnit_one_sub_of_norm_lt_one (show ‖1-a‖<1 from small)
  rw [sub_sub_cancel] at h
  obtain ⟨u,hu⟩ := h
  refine ⟨ContinuousLinearEquiv.ofUnit u,?_⟩
  exact hu

/-- The strict residual margin puts every allowed zero in the open normal ball. -/
theorem root_in_open_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E→E) (J : E→E→L[ℝ]E) (τ : ℝ) (ht : 0≤τ) (q : ℝ≥0)
    (deriv : ∀ z∈closedBall 0 τ, HasFDerivAt G (J z) z)
    (jac : ∀ z∈closedBall 0 τ, ‖ContinuousLinearMap.id ℝ E-J z‖≤q)
    (margin : ‖G 0‖+(q:ℝ)*τ<τ) (z : E) (hz : z∈closedBall 0 τ) (zero : G z=0) :
    z∈ball 0 τ := by
  let T (y : E) := y-G y
  have lip : LipschitzOnWith q T (closedBall 0 τ) := by
    apply (convex_closedBall (0:E) τ).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun y hy => ((hasFDerivAt_id y).sub (deriv y hy)).hasFDerivWithinAt)
    intro y hy
    exact_mod_cast jac y hy
  have dist_bound := lip.dist_le_mul _ hz _ (mem_closedBall_self ht)
  have est : ‖z+G 0‖≤(q:ℝ)*‖z‖ := by simpa [T,zero,dist_eq_norm] using dist_bound
  have tri := norm_sub_le (z+G 0) (G 0)
  rw [add_sub_cancel_right] at tri
  have cap : ‖z‖≤τ := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz
  have le := mul_le_mul_of_nonneg_left cap q.coe_nonneg
  change dist z 0<τ
  rw [dist_zero_right]
  linarith only [est,tri,le,margin]

/-- A real-analytic joint equation with the strict projected bounds has one global
selected zero, analytic on the open parameter ball and continuous at its boundary. -/
theorem Bounds.analytic_graph (b : Bounds) (hb : b.passes=true)
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : P×E→E)
    (reg : ∀ p∈closedBall 0 (b.r:ℝ), ∀ z∈closedBall 0 (b.tau:ℝ), ContDiffAt ℝ ω G (p,z))
    (jac : ∀ p∈closedBall 0 (b.r:ℝ), ∀ z∈closedBall 0 (b.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ E - fderiv ℝ G (p,z) ∘L ContinuousLinearMap.inr ℝ P E‖ ≤ (b.rate:ℝ))
    (res : ∀ p∈closedBall 0 (b.r:ℝ), ‖G (p,0)‖≤(b.residual:ℝ)) :
    ∃ f : P→E, (∀ p∈closedBall 0 (b.r:ℝ), f p∈ball 0 (b.tau:ℝ) ∧ G (p,f p)=0) ∧
      ContinuousOn f (closedBall 0 (b.r:ℝ)) ∧ AnalyticOnNhd ℝ f (ball 0 (b.r:ℝ)) := by
  classical
  let d : Set P := closedBall 0 (b.r:ℝ)
  let s : Set E := closedBall 0 (b.tau:ℝ)
  let j (p : P) (z : E) := fderiv ℝ G (p,z) ∘L ContinuousLinearMap.inr ℝ P E
  have ne : (ω:ℕ∞ω)≠0 := by decide
  have derivative (p : P) (hp : p∈d) (z : E) (hz : z∈s) :
      HasFDerivAt (fun z => G (p,z)) (j p z) z :=
    (reg p hp z hz).differentiableAt ne |>.hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z)
  have roots (p : P) (hp : p∈d) : ∃! z, z∈s ∧ G (p,z)=0 :=
    b.unique_projected_zero hb (fun z => G (p,z)) (j p) (derivative p hp) (jac p hp) (res p hp)
  let f (p : P) : E := if hp : p∈d then (roots p hp).exists.choose else 0
  have spec (p : P) (hp : p∈d) : f p∈s ∧ G (p,f p)=0 := by
    dsimp only [f]
    rw [dite_eq_left hp]
    exact (roots p hp).exists.choose_spec
  have tests := hb
  simp only [Bounds.passes,decide_eq_true_eq] at tests
  obtain ⟨_,ht,hq0,hq,hs,_⟩ := tests
  have tau : 0≤(b.tau:ℝ) := by exact_mod_cast ht.le
  let q : ℝ≥0 := ⟨(b.rate:ℝ),by exact_mod_cast hq0⟩
  have rate : (q:ℝ)<1 := by change (b.rate:ℝ)<1; exact_mod_cast hq
  have inside (p : P) (hp : p∈d) : f p∈ball 0 (b.tau:ℝ) := by
    have t := (Rat.cast_lt (K:=ℝ)).mpr hs
    push_cast at t
    have strict : ‖G (p,0)‖+(q:ℝ)*(b.tau:ℝ)<(b.tau:ℝ) :=
      (add_le_add (res p hp) (le_rfl : (q:ℝ)*(b.tau:ℝ) ≤ _)).trans_lt t
    exact root_in_open_ball _ _ _ tau q (derivative p hp) (jac p hp) strict (f p) (spec p hp).1 (spec p hp).2
  have local_solution (p : P) (hp : p∈d) :
      ∃ g : P→E, AnalyticAt ℝ g p ∧ g p=f p ∧ f =ᶠ[𝓝[d] p] g := by
    have cd := reg p hp (f p) (spec p hp).1
    have inv := near_id_invertible (j p (f p)) ((jac p hp _ (spec p hp).1).trans_lt rate)
    let g := cd.implicitFunction ne inv
    have fix : g p=f p := cd.implicitFunction_apply_self ne inv
    have analytic : AnalyticAt ℝ g p := (cd.contDiffAt_implicitFunction ne inv).analyticAt
    have zeros : ∀ᶠ v in 𝓝 p, G (v,g v)=0 := by
      simpa only [(spec p hp).2] using cd.eventually_apply_implicitFunction ne inv
    have open_fiber : ∀ᶠ v in 𝓝 p, g v∈ball 0 (b.tau:ℝ) :=
      analytic.continuousAt.tendsto (isOpen_ball.mem_nhds (fix.symm ▸ inside p hp))
    refine ⟨g,analytic,fix,?_⟩
    filter_upwards [self_mem_nhdsWithin,zeros.filter_mono nhdsWithin_le_nhds,
      open_fiber.filter_mono nhdsWithin_le_nhds] with v hv hz ho
    exact (roots v hv).unique (spec v hv) ⟨ball_subset_closedBall ho,hz⟩
  refine ⟨f,fun p hp => ⟨inside p hp,(spec p hp).2⟩,?_,?_⟩
  · intro p hp
    obtain ⟨g,hg,eq,local_eq⟩ := local_solution p hp
    exact hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq local_eq eq.symm
  · intro p hp
    obtain ⟨g,hg,_,local_eq⟩ := local_solution p (ball_subset_closedBall hp)
    have hd : d∈𝓝 p := Filter.mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
    rw [nhdsWithin_eq_nhds.mpr hd] at local_eq
    exact hg.congr local_eq.symm

end QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall
