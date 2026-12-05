import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2656
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2656

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2656 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9053022371138, -8455922188167, -8875276830991, 17589669499151, -8797634153271],
    ![17592186044416, -17506058214416, -17573703419578, 17566530119958, -17592041706785, 17513087176405],
    ![17592186044416, 10981546606255, 7212511034798, -8019374207534, -17565091826418, -10201777651517],
    ![17592186044416, -9642698199521, -7983365418471, -8736236916666, 17563996131370, -8793881641128],
    ![17592186044416, 7628046134405, 9208293947003, -9527828209184, -17588718141735, -7311979774906]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15084024521626, -15426677859118, -15189288034488, 297551225783, 15234390146197],
    ![0, 1738659142790, 806199691175, -949752265562, 71262950336, -1666369518739],
    ![0, 13743749268522, -16045706416181, 15658053746902, 975991265766, -14332087865010],
    ![0, -14714053868812, 15676443678861, 15269681540793, -995514800781, -15236556550060],
    ![0, -15852379064126, 14989740905263, -14788694987646, -349290641104, 16000623787613]]
  yr := Matrix.of ![
    ![4198121355352, 8847725609225, 4546339079840],
    ![83510502005, -211554972989, 128044470985],
    ![4074352508932, -8954767337384, 4880414828453]]
  yi := Matrix.of ![
    ![2421315357544, 315109036032, -2736424393576],
    ![-10352771614710, -6993931466, 10359765546176],
    ![-7947957503968, 347971402453, 7599986101515]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2656
