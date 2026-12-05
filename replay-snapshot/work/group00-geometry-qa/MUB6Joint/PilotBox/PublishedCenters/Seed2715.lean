import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2715
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2715

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2715 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17532533253047, -9489435657593, 10057976598700, -8906032758803, 8277839026328],
    ![17592186044416, -17578676424674, -8054182385817, 8097311203484, -8738752014965, 8682113577556],
    ![17592186044416, 17575137654750, -8824922402451, -8170524055175, -8743533519496, -9428343722044],
    ![17592186044416, -17592135658793, 17573494470507, -17591962096873, 17591728311534, -17573311070792],
    ![17592186044416, 17536021637348, -8797140069062, -9984987694552, -8795596062686, -7550483855464]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -1447510812448, -14813359535289, -14433368164131, 15171275171206, 15522963340662],
    ![0, -689307607640, 15640177617832, 15617892338446, -15268242303628, -15300520045010],
    ![0, 774303711697, 15218598963507, -15579715866638, -15265504623654, 14852317815087],
    ![0, -42104441346, -810741584241, -88766004418, 126904824602, 814707205404],
    ![0, 1404619149738, -15234675461809, 14483957696741, 15235566931474, -15889468316143]]
  yr := Matrix.of ![
    ![8842121196228, 8937230326853, -187165478665],
    ![256703183370, -9074096678983, 8817393495612],
    ![-140754496372, -8808962754915, 8949717251287]]
  yi := Matrix.of ![
    ![263158831072, -267330218177, 4171387106],
    ![-5107631899946, -267323586879, 5374955486824],
    ![5043590626285, 96822698290, -5140413324575]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2715
