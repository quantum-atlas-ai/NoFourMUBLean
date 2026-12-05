import MUB6Joint.PilotBox.Cap2346AffineResidual.PredictorResidual
import MUB6Joint.PilotBox.Cap2346AffineResidual.Interior
import MUB6Joint.PilotBox.Cap2346AffineResidual.CenterDisplacement
import MUB6Joint.PilotBox.Cap2346WeightedJets
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open Cap2346Subdiv (targetRead storedPhase targetOffset)
open CapPolynomialPhase (target_difference)
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)
open GramContinuation (Phase CM gram)
open Cap2346WeightedJets (leftProjection correction_bound)
open CornerOutputMatrix (action)
open Cap2346Output (normal_output normal_read)
open WeightedNormal (normal_jet)
open MatchedPhaseError (flatten)
open MatchedChart (chart)
open NormalBasis (normalCombination)
open ProjectedPredictor (Normal)

/-- Insert the real phase chart and its frozen normal correction into the target-ball
certificate, using the exact affine-predictor error on the released cap. -/
theorem transfer_inside (center : Phase) (w : Fin 4 → ℝ) (z : Normal)
    (sphere : ∑ j, (w j)^2 = sourceRadius^2) (hit : (caps 1).Hits sourceRadius w)
    (center_close : ‖flatten (center - storedPhase)‖ ≤ (1/480000 : ℝ))
    (normal_bound : ‖targetRead (normalCombination fun j => z j)‖ ≤
      (21450745506647/375000000000000 : ℝ)) :
    ∑ j, ((targetRead (chart center tangentFrame phaseHessian (WithLp.toLp 2 w) z) +
      targetOffset Real.pi) j)^2 < 1 := by
  let actual := targetRead (chart center tangentFrame phaseHessian (WithLp.toLp 2 w) z) +
    targetOffset Real.pi
  let gap := targetRead (center - storedPhase)
  let correction := targetRead (normalCombination fun j => z j)
  have difference : actual - quadraticPrediction w = gap + correction := by
    dsimp only [actual, quadraticPrediction, gap, correction]
    rw [add_sub_add_right_eq_sub]
    exact target_difference targetRead storedPhase center tangentFrame phaseHessian (WithLp.toLp 2 w) z
  refine target_inside radius_pos sphere hit actual (quadraticPrediction w) gap
    (residual_at_cap w sphere hit) (center_bound center center_close) ?_
  have h : actual - quadraticPrediction w - gap = correction := by
    rw [difference]
    abel
  rw [h]
  exact normal_bound

/-- The original chart reaches the normalized target ball once its first three
weighted Gram estimates and its posterior bound hold on the true normal root. -/
theorem gram_transfer (center : Phase) (w : Fin 4 → ℝ) (z : Normal)
    (sphere : ∑ j, (w j)^2 = sourceRadius^2) (hit : (caps 1).Hits sourceRadius w)
    (center_close : ‖flatten (center - storedPhase)‖ ≤ (1/480000 : ℝ))
    (small : ‖z‖ ≤ (59/50000 : ℝ))
    (physical : gram (chart center tangentFrame phaseHessian (WithLp.toLp 2 w) z) = (6 : ℂ) • (1 : CM))
    (h0 : ‖normal_jet (action normal_output) leftProjection center tangentFrame phaseHessian
      (WithLp.toLp 2 w) z 0 0‖ ≤ (197/10000 : ℝ))
    (h1 : ‖action normal_output z - normal_jet (action normal_output) leftProjection
      center tangentFrame phaseHessian (WithLp.toLp 2 w) z 1 0‖ ≤
      (156/5 : ℝ) * (59/50000))
    (h2 : ‖normal_jet (action normal_output) leftProjection center tangentFrame phaseHessian
      (WithLp.toLp 2 w) z 2 0‖ ≤ (984 : ℝ) * (59/50000)^2) :
    ∑ j, ((targetRead (chart center tangentFrame phaseHessian (WithLp.toLp 2 w) z) +
      targetOffset Real.pi) j)^2 < 1 := by
  refine transfer_inside center w z sphere hit center_close ?_
  have matches_read : targetRead (normalCombination fun j => z j) = action normal_output z :=
    normal_read z
  rw [matches_read]
  exact correction_bound center tangentFrame phaseHessian (WithLp.toLp 2 w) z small physical h0 h1 h2

#print axioms gram_transfer
#print axioms transfer_inside
run_cmd do
  for decl in #[``transfer_inside, ``gram_transfer] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
