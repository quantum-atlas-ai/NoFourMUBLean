import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2760
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2760

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2760 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17574693220728, -17556293110656, 17557133823075, -17592185210695, 17573851674587],
    ![17592186044416, -7921979911871, -9655276221976, -8792793815195, 17563402428385, -8785538523759],
    ![17592186044416, 8602748752757, 8681815154798, -7821422059123, -17564301029046, -9491026863802],
    ![17592186044416, -9446875479521, -8163532216801, -8788203251109, 17576923447690, -8770498544675],
    ![17592186044416, 8748613814947, 9101100350218, -9746900742064, -17576025680750, -8118973786766]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 784326474536, 1123201688963, -1109982765619, 5416083747, -802961481626],
    ![0, -15707553727339, 14705803306814, 15237184344386, 1005934868636, -15241368792497],
    ![0, 15345283435580, -15300689377909, 15757866822461, -990120791815, -14812340088316],
    ![0, 14840537506969, -15583380620604, -15239832460974, 732647210726, 15250028363882],
    ![0, -15262593689746, 15055065002736, -14645235940254, -753877371294, 15606641998558]]
  yr := Matrix.of ![
    ![4302727368452, 8818311313246, 4471147362718],
    ![4933221566240, -8863208152538, 3929986586298],
    ![43125824253, -89415077750, 46289253496]]
  yi := Matrix.of ![
    ![-2678244720192, 237818271855, 2440426448337],
    ![7533825175454, 243231084144, -7777056259598],
    ![10232796775340, -2432707687, -10230364067654]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2760
