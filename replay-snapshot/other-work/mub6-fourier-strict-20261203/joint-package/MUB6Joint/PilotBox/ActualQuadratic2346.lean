import MUB6Joint.PilotBox.Actual2346
import MUB6Joint.PilotBox.ActualEnvelope
import MUB6Joint.PilotBox.PublishedTangent
import MUB6Joint.PilotBox.QuadraticScalars
import MUB6Joint.PilotBox.QuadraticFrameNorm
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.ActualQuadratic2346
open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center Trig.Record2346 GramContinuation MatchedChart PhysicalNormalMap ProjectedPredictor
open SourceChartCoordinates
open MatchedPhaseError (flatten quadratic tangent)
open PublishedFlat.Physical (whole)
open NormalBasis (horizontal)
open Envelope (Corrected Estimates directions)

private abbrev seed := Group00.seed2346
private abbrev limits := QuadraticScalars.seed2346
private noncomputable abbrev m : SeedMatrix := (Rat.castHom ℝ).mapMatrix (MUB6Joint.MixedFourier.Pilot.chart 0).frame
private noncomputable abbrev inverse : Weights := TangentDefect.leftMatrix TangentArithmetic.Seed2346.inverse
private noncomputable abbrev second : QuadraticNormal := QuadraticFrameNorm.columns2346
private abbrev src := MUB6Joint.PilotBox.Seed2346.tables
private noncomputable abbrev correctedU := TangentCoordinates.ofScaled
  (TangentArithmetic.corrected seed.frame Group00FrameData.frame2346)
  (TangentArithmetic.correctedScale seed.frame)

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
  have h := QuadraticFrameNorm.phase_quad2346 p
  have beta : (NormalBasis.frameBound : ℝ) * (990943/65536 : ℝ) = (limits.beta:ℝ) := by
    norm_num [limits, QuadraticScalars.seed2346, QuadraticScalars.ofDirect, QuadraticNumeric.seed2346,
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
    H = phaseMatrix6 q → (∀ i j, (box src (1/2^26) i j).Mem (H i j)) →
    ∀ a : TangentNormal, (∀ j, tangentColumn m a j = correctedU j) → AnalyticBounds q a) :
    ∃ (q : Phase) (a : TangentNormal),
      Corrected limits q (rationalPoint horizontalTheta) m a second
        (NormalGram.lift seed.phases) (directions seed) := by
  obtain ⟨h,v,q,hh,hv,base,gauge,regular,near,_⟩ := Actual.seed2346 m
  obtain ⟨a, column_eq, correction⟩ := PublishedTangent.seed2346
  let H := whole (rationalPoint horizontalTheta) (h 0) (v 0)
  have in_box := Seed2346.physical (h 0) (v 0) hh hv
  have bounds := control H q base in_box a column_eq
  have data := QuadraticScalars.at_published2346
  have accepted : SourceEnclosure.BoundedEnclosure limits .direct := by
    apply SourceEnclosure.enclosure_of_frame_le limits data.1
    norm_num [limits, QuadraticScalars.seed2346, QuadraticScalars.ofDirect, NormalBasis.frameBound]
  have est : Estimates limits .direct inverse q m a second (directions seed) := by
    refine ⟨bounds.jac, bounds.res, quadratic_on_ball, ?_⟩
    intro p hp
    have gapU : (limits.gapU : ℝ) = (1 / 1073741824 : ℝ) := by
      norm_num [limits, QuadraticScalars.seed2346, QuadraticScalars.ofDirect]
    rw [data.2.1, gapU]
    exact correction p (by simpa only [data.2.1] using hp)
  have gap : Real.sqrt (CenterPhaseLift.sqMass (horizontal q-NormalGram.lift seed.phases)) ≤ (limits.gapP:ℝ) := by
    simpa only [limits, QuadraticScalars.seed2346, QuadraticScalars.ofDirect,
      Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using gauge
  exact ⟨q,a,Envelope.continue_actual seed limits .direct accepted _ m h v q base gap regular near
    inverse a second est⟩

#print axioms corrected
run_cmd do
  for ax in ← Lean.collectAxioms ``corrected do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.ActualQuadratic2346
