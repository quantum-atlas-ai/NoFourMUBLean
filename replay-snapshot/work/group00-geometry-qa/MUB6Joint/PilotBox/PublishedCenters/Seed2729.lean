import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2729
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2729

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2729 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10319998816626, -17526915009854, -9094739411024, 7756542645812, -9047073085977],
    ![17592186044416, -8849681183344, 17592180333744, -8754780731439, -8742061263842, -8837843199536],
    ![17592186044416, -17588901221654, -17592063928071, 17588247768656, -17589669635788, 17590200972441],
    ![17592186044416, -10056048828539, 17526632464653, -8817456100975, -7471914874473, -8773398705082],
    ![17592186044416, 8582446372495, -17592019904888, -8513457569634, 8454917083874, -8524072026262]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14247197417253, -1514021155302, 15058908488563, 15789903609745, -15087593525753],
    ![0, -15204214967387, -14174849725, -15259057119160, 15266347784607, 15211099151664],
    ![0, -339946519678, -65548241721, 372223386836, 297543148435, -264271773873],
    ![0, 14434711350747, 1517288459819, 15222926056732, -15926565792096, -15248360075202],
    ![0, 15356647553571, 76455786929, -15395000812971, -15427228750691, 15389126223163]]
  yr := Matrix.of ![
    ![8779301059942, 4265381449923, 4547503534551],
    ![-16663338872, 4209617640224, -4192954301352],
    ![11170964914, 4156161937829, -4167332902744]]
  yi := Matrix.of ![
    ![-5051154262775, 7778385345592, -2727231082817],
    ![27159143491, 7705568366474, -7732727509965],
    ![-10130060762927, 7628464202185, 2501596560743]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2729
