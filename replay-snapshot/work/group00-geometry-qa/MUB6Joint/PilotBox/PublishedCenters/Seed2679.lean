import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2679
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2679

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2679 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10311707518187, -17543493743727, -9148261053009, 6489451321028, -7701590086895],
    ![17592186044416, -8771568258028, 17592078111848, -8873747728590, -8755763806774, -8783184362872],
    ![17592186044416, -17585835661923, -17592047909491, 17588436314576, -17551884388806, 17549145601228],
    ![17592186044416, -9940272454762, 17543461476503, -8757840416269, -7633084774292, -8804449875596],
    ![17592186044416, 8393782812109, -17592183979549, -8400773161124, 9859095604428, -9852107320281]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14253199566438, -1307989711412, 15026454323204, 16351514650740, -15816779696094],
    ![0, -15249413107268, -61624086007, -15190181403482, 15258493044247, 15242725552510],
    ![0, -472645631718, 69714930339, 363204941407, -1190111013031, 1229836773003],
    ![0, 14514681992605, 1308422425598, 15257301237916, -15849953522008, -15230452134111],
    ![0, 15460576312819, -8523558519, -15456779099045, -14569943159947, 14574669504693]]
  yr := Matrix.of ![
    ![8791116650726, 3882395041531, 4918674352158],
    ![-5385794192, 3554137412054, -3548751617863],
    ![-35346448639, 4008242516464, -3972896067825]]
  yi := Matrix.of ![
    ![-5095879637216, 7780451010390, -2684571373175],
    ![7386831019, 8045576511365, -8052963342384],
    ![-10161572272584, 7973176278381, 2188395994202]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2679
