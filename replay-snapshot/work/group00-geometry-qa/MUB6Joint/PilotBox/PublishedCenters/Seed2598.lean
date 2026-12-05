import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2598
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2598

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2598 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10122554331749, -17532566266815, -8819490365645, 6534358736510, -7897042480215],
    ![17592186044416, -8752229052283, 17592123462387, -8880274323682, -8793026907694, -8758779223145],
    ![17592186044416, -17592005021500, -17591944044932, 17592174979820, -17564164019223, 17563752061420],
    ![17592186044416, -10059848702295, 17532320476923, -8755962577771, -7492312588503, -8816382652770],
    ![17592186044416, 8689342399913, -17592119671980, -8728633757138, 9722958734494, -9683733749705]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14388151501223, -1447110887630, 15221747584021, 16333620716912, -15720105912080],
    ![0, -15260520844248, -46924465570, -15186366838632, 15237049833282, 15256762315169],
    ![0, -79806922329, 92274272274, -19730705699, -992548299668, 999811655423],
    ![0, 14432063397459, 1450085692573, 15258378981989, -15916980300846, -15223547771176],
    ![0, 15296415870341, -48324611646, -15274029021679, -14661141949680, 14687079712665]]
  yr := Matrix.of ![
    ![8802383866594, 3793196086734, 4996606091088],
    ![6665983859, 3612673786665, -3619339770523],
    ![-34115819848, 3947513312431, -3913397492583]]
  yi := Matrix.of ![
    ![-5105892758004, 7808472158563, -2702579400559],
    ![-9295412284, 8037843282023, -8028547869738],
    ![-10175518740507, 8044299953455, 2131218787052]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2598
