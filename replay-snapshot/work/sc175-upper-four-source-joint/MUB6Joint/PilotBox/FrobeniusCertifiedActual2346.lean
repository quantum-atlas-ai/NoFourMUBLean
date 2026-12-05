import MUB6Joint.PilotBox.FrobeniusActualDirect2346
import MUB6Joint.PilotBox.FrobeniusCertifiedBallJets2346

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.FrobeniusCertifiedActual2346
open Matrix
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Trig.Record2346 (horizontalTheta)
open GramContinuation (Phase)
open SourceChartCoordinates (SeedMatrix TangentNormal tangentColumn)
open MUB6Joint.MixedFourier.Pilot (chart)
open Envelope (Corrected directions)
open FrobeniusPhysicalBall2346 (limits)

private noncomputable abbrev m : SeedMatrix := (Rat.castHom ℝ).mapMatrix (chart 0).frame

/-- The genuine seed 2346 phase has the full Gram identity and satisfies the
published affine enclosure throughout the original closed parameter ball. -/
theorem original :
    ∃ (q : Phase) (a : TangentNormal),
      Corrected limits q (rationalPoint horizontalTheta) m a QuadraticFrameNorm.columns2346
        (NormalGram.lift Group00.seed2346.phases) (directions Group00.seed2346) := by
  apply FrobeniusActualDirect2346.corrected
  intro H q center a column
  have estimates := FrobeniusPhysicalBall2346.estimates H q center.phase center.first_column center.hadamard
    (FrobeniusCertifiedBallJets2346.checked H center.inside)
  have tangent : tangentColumn m a = FrobeniusPhysicalBall2346.u := funext column
  constructor
  · simpa only [tangent] using estimates.1
  · simpa only [tangent] using estimates.2

#print axioms original
run_cmd do
  for ax in ← Lean.collectAxioms ``original do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusCertifiedActual2346
