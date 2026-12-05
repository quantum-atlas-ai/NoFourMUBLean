import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2737
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2737

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2737 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17524247896428, 9576509538248, 7688483598614, -8243909775097, -9089021509753],
    ![17592186044416, -17527711136796, 8027269988362, 9786574720325, -9336893095218, -8541426521089],
    ![17592186044416, 17530446665328, -7491091914339, -10060537234423, -8797130167911, -8773873393071],
    ![17592186044416, -17592185981994, -17580768701392, -17589346629854, 17580822240414, 17589293028410],
    ![17592186044416, 17521512305474, -10124104955295, -7417360499077, -8795075246604, -8777157648913]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 1544585862258, 14757217721684, -15823154861632, -15541009022628, 15062360300318],
    ![0, 1504776437344, -15654007357712, 14618753882081, 14909977771607, -15379500733320],
    ![0, -1472565630269, 15917554829567, -14431583432740, 15234681179144, -15248086945703],
    ![0, -1481986336, -633704733685, -316061633532, 632217662136, 319030691417],
    ![0, -1575314682997, -14387060459855, 15952046045823, -15235867590259, 15246196687288]]
  yr := Matrix.of ![
    ![8825416054689, -38978219395, 8805748209122],
    ![8776302911946, -8632953757242, -143349154705],
    ![8867379729348, -8998255573668, 130875844321]]
  yi := Matrix.of ![
    ![-381629104677, -2399208772, 384028313449],
    ![-136984258481, -5401546551032, 5538530809513],
    ![-150396523201, 4764607775345, -4614211252143]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2737
