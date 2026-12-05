import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2669
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2669

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2669 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9181104546811, -8343017148798, -8879653709347, 17587142328569, -8775552968029],
    ![17592186044416, -17526524802144, -17587879275735, 17584301102080, -17591908497261, 17529825428644],
    ![17592186044416, 10796267186125, 7613204349073, -8404965154790, -17565573031514, -10031119393311],
    ![17592186044416, -9631264332517, -7986564706395, -8726786415506, 17563637912805, -8811208502803],
    ![17592186044416, 7950440450931, 8712070737439, -9165081866852, -17585484757015, -7504130608918]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15006409601296, -15488030045044, -15186729727740, 421229790031, 15247120381458],
    ![0, 1518531587154, 389245942191, -526654130085, 98819255916, -1479942655177],
    ![0, 13889766904709, -15859512267425, 15454500010292, 967292042720, -14452046690296],
    ![0, -14721540584413, 15674814002466, 15275084571926, -1001814897685, -15226543092294],
    ![0, -15693167508746, 15283482367812, -15016200724392, -485526190982, 15911412056309]]
  yr := Matrix.of ![
    ![4304426998748, 8864854967127, 4422904078541],
    ![107618696735, -282705780709, 175087083974],
    ![4118109022693, -9008672730078, 4890563707385]]
  yi := Matrix.of ![
    ![2479638318690, 229819241692, -2709457560382],
    ![-10411261909433, -6361504086, 10417623413519],
    ![-7954473335747, 280836875205, 7673636460542]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2669
