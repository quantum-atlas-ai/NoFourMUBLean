import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2744
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2744

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2744 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8543813148652, -8754123723376, 17590155913852, -8816402049188, -9068003037052],
    ![17592186044416, -17525543835279, 17592184138103, -17592074133226, 17525278282826, -17592030496840],
    ![17592186044416, 7128144192883, -8845150973474, -17589643105019, -7414924403476, 9129388244670],
    ![17592186044416, 9840456822345, -8747445127464, -17588896479253, -10109169772937, 9012868512892],
    ![17592186044416, -8491430075712, -8837650358205, 17588271759229, -8776968101641, -9074409268086]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -15378175012084, 15259434054288, 267254088291, -15223536538151, 15075023407656],
    ![0, -1529811458659, 8189775408, 62749601079, 1532850589866, -73978507694],
    ![0, 16083363149131, 15206850892864, -299107437915, -15953178552003, -15037928052077],
    ![0, -14582538165522, -15263263529251, 340191803957, 14397558693171, 15108051197645],
    ![0, 15407161487134, -15211211193310, -371088055411, 15246305807117, -15071168045530]]
  yr := Matrix.of ![
    ![4816600327000, 8805885701304, 3969700016112],
    ![8893946760650, 17704389542, -8911651150193],
    ![-3985947292839, 8825567471356, -4839620178517]]
  yi := Matrix.of ![
    ![-2739233228478, 384612468795, 2354620759683],
    ![-4960764338667, 35432213395, 4925332125272],
    ![-7820370965463, 388294171779, 7432076793684]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2744
