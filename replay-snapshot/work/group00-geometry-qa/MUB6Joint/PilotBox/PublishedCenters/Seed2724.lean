import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2724
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2724

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2724 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10198333188872, -17514054390789, -8727896708343, 6602247430754, -8150815564911],
    ![17592186044416, -8267034355248, 17584098430521, -8858011906290, -9287588094707, -8763650118691],
    ![17592186044416, -17592148591638, -17592092611364, 17591950108356, -17576934272034, 17577039322264],
    ![17592186044416, -10227470055777, 17511038519110, -8785243167771, -7287452272778, -8803059067199],
    ![17592186044416, 8296133769375, -17581175991893, -8812984370368, 9957541164348, -9451700615878]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14334539057469, -1656172882835, 15274450198611, 16306297516127, -15590035774435],
    ![0, -15528720256045, 533378108953, -15199362976433, 14940740182615, 15253964940910],
    ![0, 36300841326, 57335630613, -91110956864, -732387478015, 729861962940],
    ![0, 14313764916315, 1687761773356, 15241539039890, -16011809678900, -15231256050659],
    ![0, 15513193555873, -622302630087, -15225515305204, -14502840541827, 14837464921244]]
  yr := Matrix.of ![
    ![8894037319907, 3776755378913, 4921393345596],
    ![101956437624, 3672900916345, -3774857353969],
    ![68582563015, 3902235536161, -3970818099176]]
  yi := Matrix.of ![
    ![-5237144902701, 7977290621588, -2740145718887],
    ![-147316391583, 8148402222201, -8001085830619],
    ![-10314050539446, 8176724165726, 2137326373720]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2724
