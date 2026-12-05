module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalCoordinates
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPublishedProjection
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Lean.Util.CollectAxioms

/-!
# Whole-ball physical Gram identity from a quantitative projected graph and a matched germ

The normal columns and seed-preserving constraints are the frozen coordinates of the release.
The independent germ is only needed near the actual center.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Metric Filter Matrix
open scoped Topology ContDiff

namespace QatlibOpenQuestions.MUB6.SeedAtlas.MatchedChart
open PhysicalNormalMap ProjectedPredictor ProjectedGram GramContinuation
open PublishedProjection (RowConvention)
open NormalBasis (normalColumn normalCombination normalCoordinates normalParameters dephase horizontal seedCell)

abbrev Directions4 := Fin 4 → Phase
abbrev Hessian4 := Fin 4 → Fin 4 → Phase
abbrev Weights := Matrix (Fin 21) (Fin 30) ℝ

noncomputable def chart (q : Phase) (u : Directions4) (h : Hessian4) (p : Parameters) (z : Normal) : Phase :=
  phaseAt q u h normalColumn (coordinates (p,z))

noncomputable def projection (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4) :
    Parameters × Normal → Normal :=
  equation w (centerWeights q) (slopes u) (curvatures h) (normals normalColumn)

/-- Select the perturbation coordinates explicitly. Both choices keep their own full derivative and residual bounds. -/
noncomputable def projectionWith (c : RowConvention) (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4) :
    Parameters × Normal → Normal :=
  equation w (centerWeights q) (c.slope u) (c.curvature h) (c.normal normalColumn)

/-- The actual normal correction is an additive combination of precisely the frozen source columns. -/
theorem chart_add (q : Phase) (u : Directions4) (h : Hessian4) (p : Parameters) (z : Normal) :
    chart q u h p z = chart q u h p 0 + normalCombination (fun j => z j) := by
  simp only [chart,phaseAt,coordinates,normalCombination,map_zero,Pi.zero_apply,zero_smul,
    Finset.sum_const_zero,add_zero]
  rfl

private theorem chart_regular (q : Phase) (u : Directions4) (h : Hessian4) (i k : Fin 6) :
    ContDiff ℝ ω (fun x : Parameters × Normal => chart q u h x.1 x.2 i k) := by
  simp only [chart,phaseAt,coordinates,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul]
  fun_prop

private theorem analytic_graph_entry (q : Phase) (u : Directions4) (h : Hessian4)
    (f : Parameters → Normal) (s : Set Parameters) (fa : AnalyticOnNhd ℝ f s) (i k : Fin 6) :
    AnalyticOnNhd ℝ (fun p => chart q u h p (f p) i k) s := by
  intro p hp
  have pair : AnalyticAt ℝ (fun v => (v,f v)) p := analyticAt_id.prod (fa p hp)
  have reg := (chart_regular q u h i k).contDiffAt (x := (p,f p))
  exact reg.analyticAt.comp (f := fun v : Parameters => (v,f v)) pair

private theorem continuous_graph_entry (q : Phase) (u : Directions4) (h : Hessian4)
    (f : Parameters → Normal) (s : Set Parameters) (fc : ContinuousOn f s) (i k : Fin 6) :
    ContinuousOn (fun p => chart q u h p (f p) i k) s := by
  have pair : ContinuousOn (fun v : Parameters => (v,f v)) s := continuousOn_id.prodMk fc
  exact Continuous.comp_continuousOn' (g := fun x : Parameters × Normal => chart q u h x.1 x.2 i k)
    (f := fun v : Parameters => (v,f v)) (chart_regular q u h i k).continuous pair

set_option maxHeartbeats 1000000 in
/-- To propagate the physical chart it suffices to supply a matched physical solution
near the center and the uniform Jacobian and predictor residual bounds. -/
theorem physical_chart_in_bounds (limits : WholeBall.Bounds) (ok : limits.passes = true) (conv : RowConvention) (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (actual : Parameters → Phase)
    (jac : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ∀ z ∈ closedBall 0 (limits.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (projectionWith conv w q u h) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (limits.rate:ℝ))
    (res : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ‖projectionWith conv w q u h (p,0)‖ ≤ (limits.residual:ℝ))
    (ct : ContinuousAt (fun p => actual p - chart q u h p 0) 0)
    (same : actual 0 = chart q u h 0 0)
    (shape : ∀ᶠ p in 𝓝 0,
      horizontal (actual p - chart q u h p 0) = actual p - chart q u h p 0 ∧
      ∀ i, dephase (actual p - chart q u h p 0) (seedCell i).1 (seedCell i).2 = 0)
    (valid : ∀ᶠ p in 𝓝 0, gram (actual p) = (6 : ℂ) • (1 : CM)) :
    ∃ f : Parameters → Normal, ContinuousOn f (closedBall 0 (limits.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (limits.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (limits.r:ℝ),
        f p ∈ ball 0 (limits.tau:ℝ) ∧
        (∀ i k, ‖phaseMatrix6 (chart q u h p (f p)) i k‖ = 1) ∧
        gram (chart q u h p (f p)) = (6 : ℂ) • (1 : CM) := by
  have passes := ok
  simp only [WholeBall.Bounds.passes,decide_eq_true_eq] at passes
  have hr : 0 < (limits.r : ℝ) := by exact_mod_cast passes.1
  have ht : 0 < (limits.tau : ℝ) := by exact_mod_cast passes.2.1
  obtain ⟨f,hf,fc,fa⟩ := limits.analytic_graph ok (projectionWith conv w q u h)
    (fun _ _ _ _ => (joint_smooth _ _ _ _ _).contDiffAt) jac res
  let G := projectionWith conv w q u h
  have gs : ContDiff ℝ ω G := joint_smooth _ _ _ _ _
  have nearby : ∀ᶠ p : Parameters in 𝓝 0, p ∈ closedBall 0 (limits.r:ℝ) :=
    Filter.mem_of_superset (ball_mem_nhds (0:Parameters) hr) ball_subset_closedBall
  have unique (p : Parameters) (hp : p ∈ closedBall 0 (limits.r:ℝ)) :
      ∀ z ∈ closedBall 0 (limits.tau:ℝ), G (p,z) = 0 → z = f p := by
    let J := fun z => fderiv ℝ G (p,z) ∘L ContinuousLinearMap.inr ℝ Parameters Normal
    have der (z : Normal) (_ : z ∈ closedBall 0 (limits.tau:ℝ)) :
        HasFDerivAt (fun t => G (p,t)) (J z) z :=
      (gs.contDiffAt.differentiableAt (by decide : (ω:ℕ∞ω) ≠ 0)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right p z)
    have one := limits.unique_projected_zero ok (fun t => G (p,t)) J der (jac p hp) (res p hp)
    intro z hz he
    exact one.unique ⟨hz,he⟩ ⟨ball_subset_closedBall (hf p hp).1,(hf p hp).2⟩
  let gap := fun p => actual p - chart q u h p 0
  have tube := NormalBasis.germ_in_normal_tube (0:Parameters) gap ct (sub_eq_zero.mpr same) ht shape
  have same_chart : ∀ᶠ p in 𝓝 0, chart q u h p (f p) = actual p := by
    filter_upwards [nearby,tube,valid] with p hp htube hv
    let z := normalParameters (gap p)
    have eqn : chart q u h p z = actual p := by
      rw [chart_add]
      change chart q u h p 0 + normalCombination (normalCoordinates (gap p)) = actual p
      rw [htube.2]
      dsimp only [gap]
      abel
    have gval : gram (chart q u h p z) = (6 : ℂ) • (1 : CM) := (congrArg gram eqn).trans hv
    have hz : G (p,z) = 0 := conv.physical_zero w q u h normalColumn (p,z) gval
    simpa only [unique p hp z (ball_subset_closedBall htube.1) hz] using eqn
  have germ : ∀ᶠ p in 𝓝 0, gram (chart q u h p (f p)) = (6 : ℂ) • (1 : CM) := by
    filter_upwards [same_chart,valid] with p he hv
    rwa [he]
  refine ⟨f,fc,fa,fun p hp => ⟨(hf p hp).1,?_⟩⟩
  exact physical_gram_on_closed_ball (fun p => chart q u h p (f p)) _ hr
    (analytic_graph_entry q u h f _ fa) (continuous_graph_entry q u h f _ fc) germ p hp

/-- The physical chart for the original calibrated normal tube. -/
theorem calibrated_physical_chart_with (conv : RowConvention) (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (actual : Parameters → Phase)
    (jac : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ∀ z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (projectionWith conv w q u h) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ))
    (res : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ‖projectionWith conv w q u h (p,0)‖ ≤ (WholeBall.Seed0.calibrated.residual:ℝ))
    (ct : ContinuousAt (fun p => actual p - chart q u h p 0) 0)
    (same : actual 0 = chart q u h 0 0)
    (shape : ∀ᶠ p in 𝓝 0,
      horizontal (actual p - chart q u h p 0) = actual p - chart q u h p 0 ∧
      ∀ i, dephase (actual p - chart q u h p 0) (seedCell i).1 (seedCell i).2 = 0)
    (valid : ∀ᶠ p in 𝓝 0, gram (actual p) = (6 : ℂ) • (1 : CM)) :
    ∃ f : Parameters → Normal, ContinuousOn f (closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
        f p ∈ ball 0 (WholeBall.Seed0.calibrated.tau:ℝ) ∧
        (∀ i k, ‖phaseMatrix6 (chart q u h p (f p)) i k‖ = 1) ∧
        gram (chart q u h p (f p)) = (6 : ℂ) • (1 : CM) :=
  physical_chart_in_bounds WholeBall.Seed0.calibrated WholeBall.Seed0.calibrated_passes conv w q u h actual jac res ct same shape valid

/-- The first-column-relative version of the projected graph. -/
theorem calibrated_physical_chart (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (actual : Parameters → Phase)
    (jac : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ∀ z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (projection w q u h) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ))
    (res : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ‖projection w q u h (p,0)‖ ≤ (WholeBall.Seed0.calibrated.residual:ℝ))
    (ct : ContinuousAt (fun p => actual p - chart q u h p 0) 0)
    (same : actual 0 = chart q u h 0 0)
    (shape : ∀ᶠ p in 𝓝 0,
      horizontal (actual p - chart q u h p 0) = actual p - chart q u h p 0 ∧
      ∀ i, dephase (actual p - chart q u h p 0) (seedCell i).1 (seedCell i).2 = 0)
    (valid : ∀ᶠ p in 𝓝 0, gram (actual p) = (6 : ℂ) • (1 : CM)) :
    ∃ f : Parameters → Normal, ContinuousOn f (closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
        f p ∈ ball 0 (WholeBall.Seed0.calibrated.tau:ℝ) ∧
        (∀ i k, ‖phaseMatrix6 (chart q u h p (f p)) i k‖ = 1) ∧
        gram (chart q u h p (f p)) = (6 : ℂ) • (1 : CM) :=
  calibrated_physical_chart_with .relativeToFirstColumn w q u h actual jac res ct same shape valid

#print axioms calibrated_physical_chart
run_cmd do
  for a in ← Lean.collectAxioms ``calibrated_physical_chart do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.MatchedChart
