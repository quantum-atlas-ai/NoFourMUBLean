import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2649
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2649

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2649 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10358161854749, -17493245481745, -8793353638635, 7129022223803, -8792771002589],
    ![17592186044416, -8459911955451, 17587969671131, -8796623622521, -9127988944597, -8795631192979],
    ![17592186044416, -17592185796173, -17592186031391, 17592185723979, -17592185605960, 17592185665129],
    ![17592186044416, -10360476016502, 17493226778560, -8795924300449, -7132761223462, -8796251282563],
    ![17592186044416, 8462225868961, -17587950980973, -8798470206790, 9131727505800, -8799718231415]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14219475827616, -1863161919095, 15236861278073, 16082973977280, -15237197508642],
    ![0, -15424490251783, 385139804105, -15234973668013, 15038777465228, 15235546650463],
    ![0, 2955381109, 676973190, -3357735825, -3927694564, 3653076090],
    ![0, 14217789790710, 1863337515106, 15235377432874, -16081316088878, -15235188649812],
    ![0, 15423220907580, -385992373306, -15233907307109, -15036507659066, 15233186431901]]
  yr := Matrix.of ![
    ![8857076258331, 3981478121479, 4753631664605],
    ![60991894552, 3981773134837, -4042765029388],
    ![60663267532, 3982646467126, -4043309734659]]
  yi := Matrix.of ![
    ![-5173211578578, 7948414530979, -2775202952402],
    ![-94767903109, 7949383022775, -7854615119666],
    ![-10251648640947, 7950100313407, 2301548327541]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2649
