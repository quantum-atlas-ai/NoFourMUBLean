import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedChart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.NormalRootSize
open Metric
open scoped ContDiff NNReal
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (CM Phase gram)
open MatchedChart (Weights Directions4 Hessian4 chart projectionWith)
open NormalBasis (normalColumn)
open PhysicalNormalMap (Parameters equation joint_smooth)
open ProjectedGram (centerWeights)
open ProjectedPredictor (Normal)
open PublishedProjection (RowConvention)

/-- The residual at the predictor gives an a posteriori bound on a fixed point
which is already known to lie inside the calibrated tube. -/
theorem fixed_size {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (q : ℝ≥0) (hq : (q : ℝ) < 1) {r : ℝ} (r0 : 0 ≤ r)
    (lip : LipschitzOnWith q T (closedBall 0 r))
    {z : E} (inside : z ∈ closedBall 0 r) (fixed : T z = z) :
    ‖z‖ ≤ ‖T 0‖ / (1 - (q : ℝ)) := by
  have displacement : ‖z - T 0‖ ≤ (q : ℝ) * ‖z‖ := by
    simpa only [fixed, dist_eq_norm, sub_zero] using lip.dist_le_mul z inside 0 (mem_closedBall_self r0)
  have tri : ‖z‖ ≤ ‖z - T 0‖ + ‖T 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z - T 0) (T 0)
  apply (le_div_iff₀ (sub_pos.mpr hq)).2
  linarith only [tri, displacement]

/-- Bound the actual Gram-zero normal correction by residual over one minus the
contractivity bound. This uses the original phase chart and its certified tube. -/
theorem chart_size (conv : RowConvention) (w : Weights) (q : Phase)
    (u : Directions4) (b : Hessian4) (p : Parameters)
    (rate : ℝ≥0) (contractive : (rate : ℝ) < 1) (τ : ℝ) (htau : 0 ≤ τ)
    (jac : ∀ z ∈ closedBall 0 τ,
      ‖ContinuousLinearMap.id ℝ Normal -
        fderiv ℝ (projectionWith conv w q u b) (p, z) ∘L
          ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (rate : ℝ))
    (z : Normal) (inside : z ∈ closedBall 0 τ)
    (physical : gram (chart q u b p z) = (6 : ℂ) • (1 : CM)) :
    ‖z‖ ≤ ‖projectionWith conv w q u b (p, 0)‖ / (1 - (rate : ℝ)) := by
  let G (y : Normal) := projectionWith conv w q u b (p, y)
  let T (y : Normal) := y - G y
  let J (y : Normal) := fderiv ℝ (projectionWith conv w q u b) (p, y) ∘L
    ContinuousLinearMap.inr ℝ Parameters Normal
  have smooth : ContDiff ℝ ω (projectionWith conv w q u b) :=
    joint_smooth w (centerWeights q) (conv.slope u) (conv.curvature b) (conv.normal normalColumn)
  have deriv (y : Normal) : HasFDerivAt G (J y) y :=
    ((smooth.differentiable (by decide : (ω : ℕ∞ω) ≠ 0)) (p, y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right p y)
  have lip : LipschitzOnWith rate T (closedBall 0 τ) := by
    apply (convex_closedBall (0 : Normal) τ).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun y _ => ((hasFDerivAt_id y).sub (deriv y)).hasFDerivWithinAt)
    intro y hy
    exact_mod_cast jac y hy
  have zero : G z = 0 := conv.physical_zero w q u b normalColumn (p, z) physical
  have fixed : T z = z := by simp only [T, zero, sub_zero]
  simpa only [T, G, zero_sub, norm_neg] using fixed_size T rate contractive htau lip inside fixed

#print axioms chart_size
run_cmd do
  for decl in [``fixed_size, ``chart_size] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.NormalRootSize
