import MUB6Joint.PilotBox.Cap2346AffineResidual.PhysicalTransfer
import MUB6Joint.PilotBox.Cap2346JetBudget

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open Cap2346Subdiv (targetRead storedPhase targetOffset)
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)
open GramContinuation (Phase CM gram)
open Cap2346WeightedJets (leftProjection)
open CornerOutputMatrix (action)
open Cap2346Output (normal_output normal_read)
open WeightedNormal (normal_jet)
open MatchedPhaseError (flatten)
open MatchedChart (chart)
open NormalBasis (normalCombination)
open ProjectedPredictor (Normal)

/-- The original Cap001 enters the interior of chart 2711 using the corrected
    all-direction tensor budgets at the true normal root. -/
theorem corrected_transfer (center : Phase) (w : Fin 4 → ℝ) (z : Normal)
    (sphere : ∑ j, (w j)^2 = sourceRadius^2) (hit : (caps 1).Hits sourceRadius w)
    (center_close : ‖flatten (center - storedPhase)‖ ≤ (1/480000 : ℝ))
    (small : ‖z‖ ≤ (59/50000 : ℝ))
    (physical : gram (chart center tangentFrame phaseHessian (WithLp.toLp 2 w) z) = (6 : ℂ) • (1 : CM))
    (h0 : ‖normal_jet (action normal_output) leftProjection center tangentFrame phaseHessian
      (WithLp.toLp 2 w) z 0 0‖ ≤ (3/125 : ℝ))
    (h1 : ‖action normal_output z - normal_jet (action normal_output) leftProjection
      center tangentFrame phaseHessian (WithLp.toLp 2 w) z 1 0‖ ≤
      (533/20 : ℝ) * (59/50000))
    (h2 : ‖normal_jet (action normal_output) leftProjection center tangentFrame phaseHessian
      (WithLp.toLp 2 w) z 2 0‖ ≤ (2278 : ℝ) * (59/50000)^2) :
    ∑ j, ((targetRead (chart center tangentFrame phaseHessian (WithLp.toLp 2 w) z) +
      targetOffset Real.pi) j)^2 < 1 := by
  refine transfer_inside center w z sphere hit center_close ?_
  have matches_read : targetRead (normalCombination fun j => z j) = action normal_output z :=
    normal_read z
  rw [matches_read]
  exact (Cap2346JetBudget.correction_bound center tangentFrame phaseHessian (WithLp.toLp 2 w) z
    small physical h0 h1 h2).trans (by norm_num)

#print axioms corrected_transfer
run_cmd do
  for ax in ← Lean.collectAxioms ``corrected_transfer do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
