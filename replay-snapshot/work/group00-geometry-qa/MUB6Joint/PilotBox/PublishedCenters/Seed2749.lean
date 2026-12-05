import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2749
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2749

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2749 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10177154165441, -17556407540003, 7872621206182, -8824739095577, -9260814780459],
    ![17592186044416, -9310768842355, 17582958761546, -8252452946831, -8840946185420, -8770976831356],
    ![17592186044416, -17583297433038, -17592061613857, -17592114819904, 17592183158092, 17583104664291],
    ![17592186044416, -9748186061247, 17554863401026, -7823944345993, -8758760247343, -8816158790860],
    ![17592186044416, 8872912126782, -17581539053128, 8203704862130, -8759923674167, -8327340306032]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14349583370753, -1121411659776, 15732350274683, -15218705257555, 14957350013401],
    ![0, -14926305416465, -569711340176, 15536474187591, 15209295853781, -15249753284731],
    ![0, -559161159816, -66166423521, 50059810972, 10077374409, 565190397957],
    ![0, 14644380435398, 1145329992904, -15756614632977, -15256773209001, 15223677413677],
    ![0, 15190669511636, 611959430569, -15562269640268, 15256105238366, -15496464540303]]
  yr := Matrix.of ![
    ![4339044138055, 4557565771037, 8695576135324],
    ![4186816227716, -4084945536289, -101870691426],
    ![4239314807068, -4163680120338, -75634686730]]
  yi := Matrix.of ![
    ![7595213796745, -2674355694988, -4920858101756],
    ![7581019245221, -7743110006411, 162090761190],
    ![7460380922772, 2538441346645, -9998822269417]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2749
