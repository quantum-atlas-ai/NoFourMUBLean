import MUB6Joint.PilotBox.Cap2346HessianAtPredictor
import MUB6Joint.PilotBox.Cap2346NormalMass.Physical
import MUB6Joint.PilotBox.Cap2346AffineResidual.PhysicalCoefficients
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace MUB6Joint.PilotBox.Cap2346ActualHessian
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Cap2346AffineResidual (sourceRadius tangentFrame phaseHessian)
open Cap2346HessianShift (target)
open Cap2346NormalMass (centerTables)
open Cap2346Output (normal_output)
open Cap2346WeightedJets (leftProjection)
open CornerOutputMatrix (action)
open DirectDifference (displacement normalLift)
open GramVariation (Phase bilinear)
open MatchedPhaseError (flatten tangent quadratic)
open NormalBasis (expanded xscale frameBound normalColumn)
open PhysicalNormalMap (Parameters coordinates)
open ProjectedGram (centerWeights phaseAt)
open ProjectedPredictor (Normal)
open WeightedNormal (normal_jet)

private theorem phase_distance (p : Parameters) (in_ball : ‖p‖ ≤ sourceRadius) :
    ‖flatten (displacement tangentFrame phaseHessian normalColumn p 0)‖ ≤ (2303/100000 : ℝ) := by
  have split : displacement tangentFrame phaseHessian normalColumn p 0 =
      tangent tangentFrame p + (1/2 : ℝ) • quadratic phaseHessian p := by
    change (0 : Phase) + tangent tangentFrame p + (1/2 : ℝ) • quadratic phaseHessian p +
      (∑ j, ((0 : Normal) j) • normalColumn j) = _
    simp
  have hn := TangentControl2346.phase_norm p
  have hq := QuadraticFrameNorm.phase_quad2346 p
  rw [split, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, show ‖(1/2 : ℝ)‖ = 1/2 by norm_num]
  calc
    _ ≤ (1 + 1/10^8 : ℝ) * ‖p‖ + 1/2 * ((frameBound : ℝ) * (990943/65536) * ‖p‖^2) := by
      exact add_le_add hn (mul_le_mul_of_nonneg_left hq (by norm_num))
    _ ≤ (1 + 1/10^8 : ℝ) * sourceRadius + 1/2 * ((frameBound : ℝ) * (990943/65536) * sourceRadius^2) := by
      gcongr
    _ ≤ _ := by
      have h : Group00.seed2346.radius = 5764607523034235/288230376151711744 := by decide +kernel
      norm_num [sourceRadius, h, frameBound]

private theorem actual_frame (z : Normal) :
    MixedTensor.along (MixedCoefficient.frame expanded xscale) z = normalLift normalColumn z := by
  unfold MixedTensor.along normalLift
  congr 1
  funext j
  congr 1
  ext i k
  exact (NormalBasis.frame_int (i,k) j).symm

/-- The actual second normal jet of the original 2346 ball has the certified
    Cap001 target bound given the bound original center and the posterior radius. -/
theorem second_on_ball (q : Phase) (H : Matrix (Fin 6) (Fin 6) ℂ) (p : Parameters) (z : Normal)
    (inside : ∀ i j, (box centerTables (1/2^26) i j).Mem (H i j))
    (weights : ∀ i k, centerWeights q i k = MixedCoefficient.products H i k)
    (in_ball : ‖p‖ ≤ sourceRadius) (small : ‖z‖ ≤ (59/50000 : ℝ)) :
    ‖normal_jet (action normal_output) leftProjection q tangentFrame phaseHessian p z 2 0‖ ≤
      (2278 : ℝ) * (59/50000)^2 := by
  apply Cap2346HessianAtPredictor.second_bound q tangentFrame phaseHessian p z small (phase_distance p in_ball)
  have h := Cap2346NormalMass.at_center H inside z z
  rw [actual_frame, mul_assoc, ← pow_two] at h
  simpa only [target, leftProjection, Cap2346NormalMass.inverse, weights] using h

#print axioms second_on_ball
run_cmd do
  for ax in ← Lean.collectAxioms ``second_on_ball do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346ActualHessian
