import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2671
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2671

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2671 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10016241590452, -17524665495725, -8767077570990, 8042625785562, -9359310353716],
    ![17592186044416, -8287832846465, 17580812147694, -8751826028903, -9319332453374, -8814006863368],
    ![17592186044416, -17592057491127, -17592147374827, 17592166249329, -17580184258170, 17580036830381],
    ![17592186044416, -10070898508204, 17526684009318, -8802454200846, -7451935933905, -8793581410780],
    ![17592186044416, 8342361210928, -17582869330875, -8862994493007, 8716640815471, -8205324246933]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14462361986309, -1539840603534, 15251995301782, 15646123490972, -14895916202912],
    ![0, -15517629861883, 632498259963, -15260751979544, 14920960171679, 15224923409786],
    ![0, 67253625998, -36885819771, -26390856935, 649716299721, -653693249013],
    ![0, 14424354857629, 1516692934925, 15231605623287, -15935923589749, -15236729826092],
    ![0, 15488383364566, -572464771583, -15196458088590, -15280876372624, 15561415868231]]
  yr := Matrix.of ![
    ![8885966689844, 4239280689739, 4466938664833],
    ![86138644321, 4355056531818, -4441195176139],
    ![109098276465, 4139400435427, -4248498711892]]
  yi := Matrix.of ![
    ![-5217694133989, 7953596413846, -2735902279856],
    ![-149763087076, 7797862445520, -7648099358444],
    ![-10298025290795, 7804513513866, 2493511776929]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2671
