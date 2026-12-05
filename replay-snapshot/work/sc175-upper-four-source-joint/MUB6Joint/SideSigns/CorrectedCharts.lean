import MUB6Joint.SideSigns.SourceBridge
import MUB6Joint.PilotBox.Envelope
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.SideSigns.Pilot
open Matrix Metric Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open MUB6Joint.MixedFourier.Pilot MUB6Joint.PilotBox.Envelope
open MatchedChart GramContinuation PhysicalNormalMap ProjectedPredictor
open SourceChartCoordinates MatchedPhaseError
open SourceEnclosure (sourceAngles)
open ObservedSides (sourcePoint)

/-- A corrected physical phase on the published closed ball supplies C1 for its original parameter chart. -/
theorem from_corrected (i : Fin 4) (limits : WholeBall.Bounds)
    (radius : limits.r = (Group00.records.get i).2.val.radius)
    (budget : limits.budget = (Group00.records.get i).2.val.normal)
    (q : Phase) (a : TangentNormal) (b : QuadraticNormal)
    (correction : Corrected limits q (fun j => ((MUB6Joint.MixedFourier.Pilot.chart i).theta j : ℝ))
      ((Rat.castHom ℝ).mapMatrix (MUB6Joint.MixedFourier.Pilot.chart i).frame) a b
      (NormalGram.lift (Group00.records.get i).2.val.phases)
      (physicalFrame (Group00.records.get i).2.val)) : MatchedChart i := by
  obtain ⟨f, _, _, _, _, completed⟩ := correction
  apply from_source_gram i
  intro w hw
  have inside : sourcePoint w ∈ closedBall 0 (limits.r : ℝ) := by
    change dist (sourcePoint w) 0 ≤ _
    rw [dist_zero_right, EuclideanSpace.norm_eq, radius]
    simpa only [sourcePoint, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, wnorm] using hw
  obtain ⟨_, hGram, corners, error⟩ := completed (sourcePoint w) inside
  refine ⟨_, hGram, ?_, ?_⟩
  · intro j
    simpa only [sourceAngles, Matrix.mulVec, dotProduct, Pi.add_apply, sourcePoint] using corners j
  · simpa only [budget] using error

#print axioms from_corrected
run_cmd do
  for ax in ← Lean.collectAxioms ``from_corrected do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Pilot
