module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedChart
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenFrameNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# The published full-radius phase budget in the true 36-entry Euclidean norm
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Metric Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.MatchedPhaseError
open GramContinuation ProjectedPredictor PhysicalNormalMap MatchedChart
open NormalBasis (Cell frame frameBound normalCombination normalColumn)

noncomputable def flatten : Phase →ₗ[ℝ] EuclideanSpace ℝ Cell where
  toFun A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Cell => ℝ)).symm (fun ij => A ij.1 ij.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem real_norm {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖x‖ = Real.sqrt (∑ j, (x j)^2) := by
  rw [← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]

theorem normal_bound (z : Normal) :
    ‖flatten (normalCombination fun j => z j)‖ ≤ (frameBound:ℝ)*‖z‖ := by
  have src := NormalBasis.frame_operator_bound (fun j => z j)
  have row (p : Cell) : flatten (normalCombination fun j => z j) p = (frame *ᵥ (fun j => z j)) p := by
    change (∑ j, (z j) • normalColumn j) p.1 p.2 = _
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,frame]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  simpa only [real_norm,row] using src

noncomputable def tangent (u : Directions4) (p : Parameters) : Phase := ∑ j, (p j) • u j
noncomputable def quadratic (h : Hessian4) (p : Parameters) : Phase := ∑ j, ∑ l, ((p j)*(p l)) • h j l

/-- The change from the quadratic predictor is exactly the normal-frame correction. -/
theorem chart_correction (q : Phase) (u : Directions4) (h : Hessian4)
    (p : Parameters) (z : Normal) :
    chart q u h p z - chart q u h p 0 = normalCombination (fun j => z j) := by
  change q + tangent u p + (1/2:ℝ) • quadratic h p + normalCombination (fun j => z j) -
    (q + tangent u p + (1/2:ℝ) • quadratic h p + normalCombination (fun j => (0 : Normal) j)) = _
  have hzero : normalCombination (fun j => (0 : Normal) j) = 0 := by
    simp [normalCombination]
  rw [hzero,add_zero]
  abel

/-- Bound the physical remainder from the quadratic predictor by the normal-frame operator bound. -/
theorem chart_predictor_error (q : Phase) (u : Directions4) (h : Hessian4)
    (p : Parameters) (z : Normal) :
    ‖flatten (chart q u h p z - chart q u h p 0)‖ ≤ (frameBound:ℝ)*‖z‖ := by
  rw [chart_correction]
  exact normal_bound z

private theorem chart_split (q : Phase) (u : Directions4) (h : Hessian4) (p : Parameters) (z : Normal) :
    chart q u h p z - q - tangent u p = (1/2:ℝ) • quadratic h p + normalCombination (fun j => z j) := by
  change q + tangent u p + (1/2:ℝ) • quadratic h p + normalCombination (fun j => z j) - q - tangent u p = _
  abel

/-- For a normal root in the actual source tube, the frozen source frame bound and a
bound for the quadratic term yield the calibrated budget relative to the stored tangent. -/
theorem phase_error_of_frame_le (limits : WholeBall.Bounds) (ok : limits.passes = true) (frameSize : (NormalBasis.frameBound : ℝ) ≤ (limits.x : ℝ)) (q storedCenter : Phase) (u storedU : Directions4) (h : Hessian4)
    (p : Parameters) (z : Normal)
    (tube : z ∈ closedBall 0 (limits.tau:ℝ))
    (h2 : ‖flatten (quadratic h p)‖ ≤ (limits.beta:ℝ)*(limits.r:ℝ)^2)
    (center : ‖flatten q-flatten storedCenter‖ ≤ (limits.gapP:ℝ))
    (first : ‖flatten (tangent u p)-flatten (tangent storedU p)‖ ≤
      (limits.r:ℝ)*(limits.gapU:ℝ)) :
    ‖flatten (chart q u h p z)-flatten storedCenter-flatten (tangent storedU p)‖ <
      (limits.budget:ℝ) := by
  have nz : ‖z‖ ≤ (limits.tau:ℝ) := by simpa only [mem_closedBall,dist_zero_right] using tube
  have x0 : (0:ℝ) ≤ (frameBound:ℝ) := by norm_num [frameBound]
  have dn : ‖flatten (normalCombination (fun j => z j))‖ ≤ (limits.x:ℝ)*(limits.tau:ℝ) :=
    (normal_bound z).trans ((mul_le_mul_of_nonneg_left nz x0).trans
      (mul_le_mul_of_nonneg_right frameSize ((norm_nonneg z).trans nz)))
  have dd : ‖flatten (chart q u h p z)-flatten q-flatten (tangent u p)‖ ≤ (limits.direct:ℝ) := by
    rw [← map_sub,← map_sub,chart_split,map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    have half : ‖(1/2:ℝ)‖ = 1/2 := by norm_num
    rw [half]
    have rhs : (limits.direct:ℝ) = (1/2:ℝ)*((limits.beta:ℝ)*(limits.r:ℝ)^2) + (limits.x:ℝ)*(limits.tau:ℝ) := by
      unfold WholeBall.Bounds.direct
      push_cast
      ring
    rw [rhs]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) dn
  exact limits.stored_phase_error ok _ _ _ _ _ dd center (by
    simpa only [Rat.cast_mul] using first)

/-- An exactly calibrated frame is a special case of the operator-norm inequality. -/
theorem phase_error_in_bounds (limits : WholeBall.Bounds) (ok : limits.passes = true) (frameSize : (NormalBasis.frameBound : ℝ) = (limits.x : ℝ)) (q storedCenter : Phase) (u storedU : Directions4) (h : Hessian4)
    (p : Parameters) (z : Normal)
    (tube : z ∈ closedBall 0 (limits.tau:ℝ))
    (h2 : ‖flatten (quadratic h p)‖ ≤ (limits.beta:ℝ)*(limits.r:ℝ)^2)
    (center : ‖flatten q-flatten storedCenter‖ ≤ (limits.gapP:ℝ))
    (first : ‖flatten (tangent u p)-flatten (tangent storedU p)‖ ≤
      (limits.r:ℝ)*(limits.gapU:ℝ)) :
    ‖flatten (chart q u h p z)-flatten storedCenter-flatten (tangent storedU p)‖ <
      (limits.budget:ℝ) :=
  phase_error_of_frame_le limits ok frameSize.le q storedCenter u storedU h p z tube h2 center first

/-- The phase estimate specialized to the original calibrated normal tube. -/
theorem phase_error (q storedCenter : Phase) (u storedU : Directions4) (h : Hessian4)
    (p : Parameters) (z : Normal)
    (tube : z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ))
    (h2 : ‖flatten (quadratic h p)‖ ≤ (WholeBall.Seed0.calibrated.beta:ℝ)*(WholeBall.Seed0.calibrated.r:ℝ)^2)
    (center : ‖flatten q-flatten storedCenter‖ ≤ (WholeBall.Seed0.calibrated.gapP:ℝ))
    (first : ‖flatten (tangent u p)-flatten (tangent storedU p)‖ ≤
      (WholeBall.Seed0.calibrated.r:ℝ)*(WholeBall.Seed0.calibrated.gapU:ℝ)) :
    ‖flatten (chart q u h p z)-flatten storedCenter-flatten (tangent storedU p)‖ <
      (WholeBall.Seed0.calibrated.budget:ℝ) :=
  phase_error_in_bounds WholeBall.Seed0.calibrated WholeBall.Seed0.calibrated_passes rfl q storedCenter u storedU h p z tube h2 center first

#print axioms phase_error
#print axioms chart_predictor_error
run_cmd do
  for decl in [``phase_error, ``chart_correction, ``chart_predictor_error] do
    for a in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.MatchedPhaseError
