import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2733
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2733

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2733 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 17592184864859, -8790824387425, -8760863368054, -8795890743161, -8836792410635],
    ![17592186044416, -17525258344147, 10593109497130, 7176377574988, -9329065108237, -8507349664150],
    ![17592186044416, -17592168451559, 8275257027694, 9039251771138, -8253289193354, -9061237198334],
    ![17592186044416, 17525213119712, -10089626955763, -7457184786657, -8795172293738, -8775415127970],
    ![17592186044416, -17592157233281, -17580101226051, -17589767235832, 17581231294075, 17588608356673]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 6442201802, -15238320655860, 15255565635782, -15235396806638, 15211709624913],
    ![0, -1533078534279, -14045320964761, 16061899474301, 14914876936389, -15398376911650],
    ![0, 24879576084, 15524339952054, -15092280716953, -15536029972686, 15079091161501],
    ![0, 1533595425800, 14411260795464, -15933468074434, 15235811568302, -15247199715133],
    ![0, -31838669408, -651959126898, -291716318696, 620738274633, 354775840368]]
  yr := Matrix.of ![
    ![4167414023671, 8782623736531, 4642148284215],
    ![4114427302167, 294615838, -4114721918005],
    ![3930020203480, -13962387517, -3916057815962]]
  yi := Matrix.of ![
    ![7796532650478, -5072433399799, -2724099250678],
    ![7722338477446, -10143293024555, 2420954547109],
    ![7857418872837, 21099759853, -7878518632690]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2733
