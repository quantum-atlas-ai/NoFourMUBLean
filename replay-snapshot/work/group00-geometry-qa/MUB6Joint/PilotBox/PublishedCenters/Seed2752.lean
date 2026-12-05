import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2752
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2752

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2752 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10319998816627, -8849681183344, -17588901221654, -10056048828536, 8582446372492],
    ![17592186044416, -17526915009854, 17592180333744, -17592063928071, 17526632464654, -17592019904888],
    ![17592186044416, -9094739411027, -8754780731439, 17588247768656, -8817456100975, -8513457569631],
    ![17592186044416, 7756542645812, -8742061263841, -17589669635788, -7471914874476, 8454917083877],
    ![17592186044416, -9047073085974, -8837843199536, 17590200972441, -8773398705082, -8524072026266]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 14247197417253, 15204214967387, 339946519682, -14434711350749, -15356647553573],
    ![0, 1514021155299, 14174849726, 65548241720, -1517288459816, -76455786929],
    ![0, -15058908488561, 15259057119160, -372223386840, -15222926056732, 15395000812973],
    ![0, -15789903609745, -15266347784608, -297543148432, 15926565792095, 15427228750690],
    ![0, 15087593525755, -15211099151664, 264271773869, 15248360075202, -15389126223161]]
  yr := Matrix.of ![
    ![4178704210244, 8765388942918, 4648092891253],
    ![-8674918851397, -22551482139, 8697470333536],
    ![-4628992999771, 8785924563693, -4156931563922]]
  yi := Matrix.of ![
    ![7778965179419, -381015415379, -7397949764039],
    ![5228003430352, -34145682666, -5193857747686],
    ![2736836210204, -379179195235, -2357657014970]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2752
