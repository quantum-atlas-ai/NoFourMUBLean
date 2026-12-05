import MUB6Joint.PilotBox.Actual2634
import MUB6Joint.PilotBox.ActualEnvelope
import MUB6Joint.PilotBox.PublishedTangentMore
import MUB6Joint.PilotBox.FrobeniusEnclosure
import MUB6Joint.PilotBox.PhysicalWeights
import MUB6Joint.PilotBox.QuadraticFrameNorm
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FrobeniusActualDirect2634
open Matrix Metric Filter
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center Trig.Record2634 GramContinuation MatchedChart PhysicalNormalMap ProjectedPredictor
open scoped Topology
open SourceChartCoordinates
open SourceEnclosure (sourceAngles)
open MatchedPhaseError (flatten quadratic tangent)
open PublishedFlat.Physical (whole)
open NormalBasis (horizontal)
open Envelope (Corrected Estimates directions)

private abbrev seed := Group00.seed2634
private abbrev limits := QuadraticScalars.ofDirect FrobeniusBudget.seed2634
private noncomputable abbrev m : SeedMatrix := (Rat.castHom ℝ).mapMatrix (MUB6Joint.MixedFourier.Pilot.chart 3).frame
private noncomputable abbrev inverse : Weights := TangentDefect.leftMatrix TangentArithmetic.Seed2634.inverse
private noncomputable abbrev second : QuadraticNormal := QuadraticFrameNorm.columns2634
private abbrev src := MUB6Joint.PilotBox.Seed2634.tables
private noncomputable abbrev correctedU := TangentCoordinates.ofScaled
  (TangentArithmetic.corrected seed.frame Group00FrameData.frame2634)
  (TangentArithmetic.correctedScale seed.frame)

/-- The exact dephased Hadamard center whose coefficients enter the interval proofs. -/
structure PhysicalCenter (H : Matrix (Fin 6) (Fin 6) ℂ) (q : Phase) : Prop where
  phase : H = phaseMatrix6 q
  first_column : ∀ i, H i 0=1
  hadamard : FourierPilot.Physical H
  inside : ∀ i j, (box src (1/2^26) i j).Mem (H i j)

/-- It remains to bound the actual normal Jacobian across the tube and the projected residual on the predictor. -/
structure AnalyticBounds (q : Phase) (a : TangentNormal) : Prop where
  jac : ∀ p ∈ closedBall 0 (limits.r:ℝ), ∀ z ∈ closedBall 0 (limits.tau:ℝ),
    ‖ContinuousLinearMap.id ℝ Normal -
      fderiv ℝ (projectionWith .direct inverse (horizontal q) (tangentColumn m a) (quadraticColumn second)) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (limits.rate:ℝ)
  res : ∀ p ∈ closedBall 0 (limits.r:ℝ),
    ‖projectionWith .direct inverse (horizontal q) (tangentColumn m a) (quadraticColumn second) (p,0)‖ ≤
      (limits.residual:ℝ)

private theorem quadratic_on_ball (p : Parameters) (inside : p ∈ closedBall 0 (limits.r:ℝ)) :
    ‖flatten (quadratic (quadraticColumn second) p)‖ ≤ (limits.beta:ℝ)*(limits.r:ℝ)^2 := by
  have h := QuadraticFrameNorm.phase_quad2634 p
  have beta : (NormalBasis.frameBound : ℝ) * (1028361/65536 : ℝ) = (limits.beta:ℝ) := by
    norm_num [limits, FrobeniusBudget.seed2634, FrobeniusBudget.update, QuadraticScalars.ofDirect, QuadraticNumeric.seed2634,
      NormalBasis.frameBound]
  rw [beta] at h
  have nonnegative : 0 ≤ (limits.beta:ℝ) := by
    rw [← beta]
    norm_num [NormalBasis.frameBound]
  have size : ‖p‖ ≤ (limits.r:ℝ) := by simpa only [mem_closedBall, dist_zero_right] using inside
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) size 2) nonnegative)

/-- The checked original chart, quadratic frame, phase gauge and scalar budget now need
only the two analytic bounds on the same physical center. -/
theorem corrected (control : ∀ (H : Matrix (Fin 6) (Fin 6) ℂ) (q : Phase),
    PhysicalCenter H q →
    ∀ a : TangentNormal, (∀ j, tangentColumn m a j = correctedU j) → AnalyticBounds q a) :
    ∃ (q : Phase) (a : TangentNormal),
      Corrected limits q (rationalPoint horizontalTheta) m a second
        (NormalGram.lift seed.phases) (directions seed) := by
  obtain ⟨h,v,q,hh,hv,base,gauge,regular,near,_⟩ := Actual.seed2634 m
  obtain ⟨a, column_eq, correction⟩ := PublishedTangent.seed2634
  let H := whole (rationalPoint horizontalTheta) (h 0) (v 0)
  have in_box := Seed2634.physical (h 0) (v 0) hh hv
  have first : ∀ i, H i 0=1 := PhysicalWeights.first_column _ _ _
  have at0 : sourceAngles (rationalPoint horizontalTheta) m 0 = rationalPoint horizontalTheta := by
    funext i
    simp [sourceAngles]
  have physical : FourierPilot.Physical H := by
    simpa only [at0] using near.self_of_nhds
  have bounds := control H q ⟨base,first,physical,in_box⟩ a column_eq
  have data := FrobeniusEnclosure.at2634
  have accepted : SourceEnclosure.BoundedEnclosure limits .direct := by
    apply SourceEnclosure.enclosure_of_frame_le limits data.1
    norm_num [limits, FrobeniusBudget.seed2634, FrobeniusBudget.update, QuadraticScalars.ofDirect, NormalBasis.frameBound]
  have gapU : (limits.gapU:ℝ) = 1/1073741824 := by
    norm_num [limits, QuadraticScalars.ofDirect]
  have est : Estimates limits .direct inverse q m a second (directions seed) := by
    refine ⟨bounds.jac, bounds.res, quadratic_on_ball, ?_⟩
    intro p hp
    have original : p ∈ closedBall 0 (Group00.seed2634.radius:ℝ) := by
      simpa only [data.2.1] using hp
    simpa only [data.2.1, gapU] using correction p original
  have gap : Real.sqrt (CenterPhaseLift.sqMass (horizontal q-NormalGram.lift seed.phases)) ≤ (limits.gapP:ℝ) := by
    simpa only [limits, FrobeniusBudget.seed2634, FrobeniusBudget.update, QuadraticScalars.ofDirect,
      Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using gauge
  exact ⟨q,a,Envelope.continue_actual seed limits .direct accepted _ m h v q base gap regular near
    inverse a second est⟩

#print axioms corrected
run_cmd do
  for ax in ← Lean.collectAxioms ``corrected do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusActualDirect2634
