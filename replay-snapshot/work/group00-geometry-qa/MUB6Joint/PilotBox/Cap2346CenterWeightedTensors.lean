import MUB6Joint.PilotBox.Cap2346WeightedCubic
import MUB6Joint.PilotBox.Cap2346WeightedQuartic
import MUB6Joint.PilotBox.Cap2346WeightedMixed
import MUB6Joint.PilotBox.Cap2346WeightedQJac
import MUB6Joint.PilotBox.SplitCubicBinding2346
import MUB6Joint.PilotBox.SplitQuarticBinding2346
import MUB6Joint.PilotBox.SplitMixedBinding2346
import MUB6Joint.PilotBox.SplitJacobianBinding2346
import MUB6Joint.PilotBox.RayCoefficients
import MUB6Joint.PilotBox.Cap2346NormalReadout
import MUB6Joint.PilotBox.CenterJets2346
import MUB6Joint.PilotBox.SecondBinding2346

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace MUB6Joint.PilotBox.Cap2346CenterWeightedTensors
open Matrix TangentArithmetic TensorColumns
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open Cap2346Output (normal_output)
open CornerOutputMatrix (action)
open DirectDifference (centerProducts normalLift)
open FirstOrderGram (horizontalDirection)
open GramVariation (Phase delta bilinear)
open HigherJets (project)
open MatchedPhaseError (tangent quadratic)
open NormalBasis (normalColumn expanded xscale)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal projected)
open QuadraticRayJacobian (normalWeight)
open SourceChartCoordinates (quadraticColumn)

private abbrev src := MUB6Joint.PilotBox.Seed2346.tables
private abbrev inv := TangentArithmetic.Seed2346.inverse
private abbrev frame := Group00.seed2346.frame
private abbrev u := TangentControl2346.phaseFrame
private abbrev b := quadraticColumn QuadraticFrameNorm.columns2346
private abbrev w := TangentDefect.leftMatrix inv
private abbrev uGrid := corrected frame Group00FrameData.frame2346
private abbrev qGrid := QuadraticPhysical2346.grid
private abbrev du := correctedScale frame
private abbrev dq := QuadraticPhysical2346.den

private theorem tangent_eq (p : Parameters) : tangent u p = horizontalDirection uGrid du p := rfl
private theorem quad_eq (p : Parameters) :
    quadratic b p = horizontalDirection qGrid dq (MixedTensor.dyad p p) :=
  (QuadraticPhysical2346.along p).symm

/-- The actual third residual jet uses the complete output-weighted tensor. -/
theorem residual_three (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖action normal_output (projected w (centerProducts H) (delta (tangent u p))
      (delta (quadratic b p)) 3 0)‖ ≤ (17172 : ℝ) * ‖p‖^3 := by
  rw [tangent_eq, quad_eq, CubicPredictor.action H inv uGrid qGrid du dq (by decide +kernel) (by decide +kernel)]
  simpa only [cube_norm] using
    Cap2346WeightedCubic.operator_bound _ (SplitCubicBinding2346.interval H inside) (cube p)

/-- The actual fourth residual jet uses the complete output-weighted quartic tensor. -/
theorem residual_four (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) :
    ‖action normal_output (projected w (centerProducts H) (delta (tangent u p))
      (delta (quadratic b p)) 4 0)‖ ≤ (16434 : ℝ) * ‖p‖^4 := by
  rw [tangent_eq, quad_eq, QuarticPredictor.action H inv uGrid qGrid du dq (by decide +kernel) (by decide +kernel)]
  simpa only [fourth_norm] using
    Cap2346WeightedQuartic.operator_bound _ (SplitQuarticBinding2346.interval H inside) (fourth p)

/-- The bound for the actual first normal-action jet in the target coordinates. -/
theorem normal_one (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) (z : Normal) :
    ‖action normal_output (projected w (normalWeight (centerProducts H) (normalLift normalColumn z))
      (delta (tangent u p)) (delta (quadratic b p)) 1 0)‖ ≤ (1180 : ℝ) * ‖p‖ * ‖z‖ := by
  rw [RayCoefficients.first_at_zero, ← QuadraticJacobian.normal_columns z]
  change ‖action normal_output (project w (bilinear (fun i k => -MixedCoefficient.products H i k)
    (MixedTensor.along (MixedCoefficient.frame uGrid du) p)
    (MixedTensor.along (MixedCoefficient.frame expanded xscale) z)))‖ ≤ _
  have action_eq := MixedTensor.action w (fun i k => -MixedCoefficient.products H i k)
    (MixedCoefficient.frame uGrid du) (MixedCoefficient.frame expanded xscale)
    (ProjectedTensorBox.physical H inv SplitMixedBinding2346.product MixedCoefficient.quarter SplitMixedBinding2346.den)
    (fun i j out => MixedCoefficient.column H inv uGrid expanded du xscale
      (by decide +kernel) (by decide +kernel) i j out) p z
  rw [action_eq]
  simpa only [MixedTensor.dyad_norm, mul_assoc] using
    Cap2346WeightedMixed.operator_bound _ (SplitMixedBinding2346.in_box H inside) (MixedTensor.dyad p z)

/-- The bound for the actual second normal-action jet in the target coordinates. -/
theorem normal_two (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) (z : Normal) :
    ‖action normal_output (projected w (normalWeight (centerProducts H) (normalLift normalColumn z))
      (delta (tangent u p)) (delta (quadratic b p)) 2 0)‖ ≤ (9890 : ℝ)*‖p‖^2*‖z‖ := by
  rw [tangent_eq, quad_eq, QuadraticJacobian.second_action H inv uGrid qGrid du dq
    (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  simpa only [MixedTensor.dyad_norm, pow_two, mul_assoc] using
    Cap2346WeightedQJac.operator_bound _ (SplitJacobianBinding2346.interval H inside)
      (MixedTensor.dyad (MixedTensor.dyad p p) z)

/-- The remaining centered derivatives use the certified small unweighted defects. -/
theorem small_jets (H : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box src (1/2^26) i k).Mem (H i k)) (p : Parameters) (z : Normal) :
    (‖action normal_output (projected w (centerProducts H) (delta (tangent u p))
      (delta (quadratic b p)) 1 0)‖ ≤ (1563/65536 : ℝ)*‖p‖) ∧
    (‖action normal_output (projected w (centerProducts H) (delta (tangent u p))
      (delta (quadratic b p)) 2 0)‖ ≤ (3*1563/65536 : ℝ)*‖p‖^2) ∧
    ‖action normal_output z - action normal_output (projected w
      (normalWeight (centerProducts H) (normalLift normalColumn z))
      (delta (tangent u p)) (delta (quadratic b p)) 0 0)‖ ≤ (1563/2048 : ℝ)*‖z‖ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tangent_eq]
    exact (Cap2346NormalReadout.norm_le _).trans
      ((mul_le_mul_of_nonneg_left (CenterJets2346.residual_origin H inside p _) (by norm_num)).trans_eq (by ring))
  · exact (Cap2346NormalReadout.norm_le _).trans
      ((mul_le_mul_of_nonneg_left (SecondBinding2346.bound H inside p) (by norm_num)).trans_eq (by ring))
  · rw [← map_sub]
    exact (Cap2346NormalReadout.norm_le _).trans
      ((mul_le_mul_of_nonneg_left (CenterJets2346.jac_origin H inside _ _ z) (by norm_num)).trans_eq (by ring))

#print axioms small_jets
run_cmd do
  for decl in #[``residual_three, ``residual_four, ``normal_one, ``normal_two, ``small_jets] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346CenterWeightedTensors
