import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2761
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2761

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2761 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17539347645761, -9798793211315, 9020060283107, 8601552657727, -7875658128174],
    ![17592186044416, -17566955271751, -7787684554036, 8894079039352, 8592822972719, -9724448230700],
    ![17592186044416, 17566542348124, -8770557162412, -7995513302889, -9627641178095, -8765016749144],
    ![17592186044416, -17592185887971, 17552961956044, -17558426396275, -17554891892137, 17560356175922],
    ![17592186044416, 17539760412943, -8788113072697, -9952385667711, -7604028604630, -8787419112321]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -1362458800290, -14610566772827, -15103758549132, 15345953919444, 15730830202805],
    ![0, -941855775393, 15774567477689, 15178286064741, -15350843728631, -14660154038406],
    ![0, 949526067531, 15249994651875, -15670251333169, 14723910321895, -15253179708132],
    ![0, -2346149091, -1174110893828, 1089344898529, 1144893216298, -1057781071909],
    ![0, 1357134657243, -15239884462909, 14506378919030, -15863913729005, 15240284615642]]
  yr := Matrix.of ![
    ![8819517536446, -95120557069, 8867789065040],
    ![49951750577, 8850787618192, -8900739368770],
    ![23977879621, 8847666264693, -8871644144314]]
  yi := Matrix.of ![
    ![288499227147, -2688362962, -285810864184],
    ![-5344597158596, 5180130896705, 164466261891],
    ![4805752257090, -5179350010429, 373597753339]]

private theorem checks : Checks tables horizontal vertical horizontalTheta horizontalCenter verticalCenter
    horizontalSide verticalSide horizontalSeed := by
  constructor <;> decide +kernel

/-- The completed matrix through the two original sides has the certified center rectangle. -/
theorem physical (h v : Space) (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) :
    ∀ i j, (box tables (1/2^26) i j).Mem (whole (rationalPoint horizontalTheta) h v i j) :=
  encloses checks h v hh hv

#print axioms physical
run_cmd do
  for decl in #[``physical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PublishedCenters.Seed2761
