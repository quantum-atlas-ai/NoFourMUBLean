import MUB6Joint.PilotBox.Cap2346HessianShift
import MUB6Joint.PilotBox.PredictorOriginJets

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace MUB6Joint.PilotBox.Cap2346HessianAtPredictor
open QatlibOpenQuestions.MUB6.SeedAtlas
open Cap2346HessianShift (target variation)
open Cap2346Output (normal_output)
open Cap2346WeightedJets (leftProjection)
open CornerOutputMatrix (action)
open DirectDifference (displacement normalLift rowDerivative)
open GramVariation (Phase delta bilinear)
open MatchedChart (Directions4 Hessian4)
open MatchedPhaseError (flatten)
open NormalBasis (normalColumn frameBound)
open PhysicalNormalMap (Parameters coordinates)
open ProjectedGram (centerWeights)
open ProjectedPredictor (Normal Coefficients projected)
open PublishedProjection (rowDiff phase_delta)
open WeightedNormal (normal_jet normal_coeffs)

private theorem predictor_weights (q : Phase) (u : Directions4) (b : Hessian4) (p : Parameters) :
    normal_coeffs q u b p = fun i k => centerWeights q i k * Complex.exp
      (Complex.I * (delta (displacement u b normalColumn p 0) i k : ℂ)) := by
  funext i k
  have shift_eq := phase_delta (0 : Phase) u b normalColumn (coordinates (p, 0)) i k
  have zero : rowDiff (0 : Phase) i k = 0 := sub_self 0
  rw [zero, zero_add] at shift_eq
  change delta (displacement u b normalColumn p 0) i k = _ at shift_eq
  rw [shift_eq] <;> rfl

private theorem second_jet (q : Phase) (u : Directions4) (b : Hessian4)
    (p : Parameters) (z : Normal) :
    normal_jet (action normal_output) leftProjection q u b p z 2 0 =
      target (bilinear (fun i k => -normal_coeffs q u b p i k)
        (normalLift normalColumn z) (normalLift normalColumn z)) := by
  let c := normal_coeffs q u b p
  let a := normalLift normalColumn z
  have dz : delta (0 : Phase) = 0 := by funext i k; simp [delta]
  have stationary : rowDerivative c 0 0 = 0 := by funext i; simp [rowDerivative, dz]
  have sign : bilinear (fun i k => -c i k) a a = -bilinear c a a := by
    funext i
    simp only [bilinear, neg_mul, Finset.sum_neg_distrib, Pi.neg_apply]
  change action normal_output (projected leftProjection c (delta a) 0 2 0) = _
  rw [← dz, PredictorOriginJets.second, stationary, map_zero, zero_sub, ← map_neg, ← sign] <;> rfl

/-- The true weighted second normal jet satisfies the rounded bound once the
    physical center tensor and unweighted phase displacement have been bound. -/
theorem second_bound (q : Phase) (u : Directions4) (b : Hessian4) (p : Parameters)
    (z : Normal) (small : ‖z‖ ≤ (59/50000 : ℝ))
    (distance : ‖flatten (displacement u b normalColumn p 0)‖ ≤ (2303/100000 : ℝ))
    (center : ‖target (bilinear (fun i k => -centerWeights q i k)
        (normalLift normalColumn z) (normalLift normalColumn z))‖ ≤ 2200 * ‖z‖^2) :
    ‖normal_jet (action normal_output) leftProjection q u b p z 2 0‖ ≤
      (2278 : ℝ) * (59/50000)^2 := by
  let a := displacement u b normalColumn p 0
  let v := normalLift normalColumn z
  let c := centerWeights q
  let base := bilinear (fun i k => -c i k) v v
  let moved := bilinear (fun i k => -(c i k * Complex.exp (Complex.I * (delta a i k : ℂ)))) v v
  have unit (i k) : ‖c i k‖ ≤ 1 := by
    simp [c, centerWeights, SideGram.cis, Complex.norm_exp, Complex.mul_re]
  have displacement_bound := variation c a v unit
  have normal_bound : ‖flatten v‖ ≤ (frameBound : ℝ) * (59/50000) :=
    (MatchedPhaseError.normal_bound z).trans (mul_le_mul_of_nonneg_left small (by norm_num [frameBound]))
  have sum : target moved = target (moved - base) + target base := by
    unfold target
    rw [map_sub, map_sub, sub_add_cancel]
  rw [second_jet, predictor_weights]
  change ‖target moved‖ ≤ _
  rw [sum]
  calc
    _ ≤ ‖target (moved - base)‖ + ‖target base‖ := norm_add_le _ _
    _ ≤ 3385 * ‖flatten a‖ * ‖flatten v‖^2 + 2200 * ‖z‖^2 :=
      add_le_add displacement_bound center
    _ ≤ 3385 * (2303/100000 : ℝ) * ((frameBound : ℝ) * (59/50000))^2 +
          2200 * (59/50000)^2 := by gcongr
    _ ≤ _ := by norm_num [frameBound]

#print axioms second_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``second_bound do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346HessianAtPredictor
