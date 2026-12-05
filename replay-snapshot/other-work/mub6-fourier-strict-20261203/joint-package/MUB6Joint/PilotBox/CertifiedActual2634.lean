import MUB6Joint.PilotBox.ActualDirect2634
import MUB6Joint.PilotBox.CertifiedBallJets2634

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.CertifiedActual2634
open Matrix
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Trig.Record2634 (horizontalTheta)
open GramContinuation (Phase)
open SourceChartCoordinates (SeedMatrix TangentNormal tangentColumn)
open MUB6Joint.MixedFourier.Pilot (chart)
open Envelope (Corrected directions)
open PhysicalBall2634 (limits)

private noncomputable abbrev m : SeedMatrix := (Rat.castHom ℝ).mapMatrix (chart 3).frame

/-- The genuine seed 2634 phase has the full Gram identity and satisfies the
published affine enclosure throughout the original closed parameter ball. -/
theorem original :
    ∃ (q : Phase) (a : TangentNormal),
      Corrected limits q (rationalPoint horizontalTheta) m a QuadraticFrameNorm.columns2634
        (NormalGram.lift Group00.seed2634.phases) (directions Group00.seed2634) := by
  apply ActualDirect2634.corrected
  intro H q center a column
  have estimates := PhysicalBall2634.estimates H q center.phase center.first_column center.hadamard
    (CertifiedBallJets2634.checked H center.inside)
  have tangent : tangentColumn m a = PhysicalBall2634.u := funext column
  constructor
  · simpa only [tangent] using estimates.1
  · simpa only [tangent] using estimates.2

#print axioms original
run_cmd do
  for ax in ← Lean.collectAxioms ``original do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.CertifiedActual2634
