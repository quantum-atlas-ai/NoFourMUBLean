import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2742
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2742

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2742 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8847733110431, -17558816856814, 9800458152054, 7294858489582, -8280952718808],
    ![17592186044416, -8699210608660, -17504697668198, 7190931492391, 10740027166219, -9319236426167],
    ![17592186044416, -8803563295788, 17508397424421, -7261103042364, -10242794583468, -8793122547218],
    ![17592186044416, 17591885466674, -17592173224783, -17592011673271, -17581579594381, 17581692981345],
    ![17592186044416, -8833564496211, 17555104280957, -9730460973225, -7802697522368, -8780567333569]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15205348684852, -1083032968207, -14609450018094, 16008436820574, -15521302519126],
    ![0, -15290805884829, -1752304016528, 16055388942442, -13933299189002, 14921020147917],
    ![0, -15230964615493, 1714942987351, -16023775848080, 14302802835187, 15236994641036],
    ![0, 102837487225, -21237951218, -78326935542, -610793572163, 607520971698],
    ![0, 15213584328245, 1141631948602, 14656163859274, -15767146894596, -15244233241525]]
  yr := Matrix.of ![
    ![-185086803625, 8841638069167, 8935634778874],
    ![9291208576024, -440879019416, -8850329556608],
    ![8405377619375, 578543745953, -8983921365329]]
  yi := Matrix.of ![
    ![-2016329497, 358799181064, -356782851567],
    ![-4464647055646, 4834324711195, -369677655550],
    ![5980201300727, -5278998159258, -701203141469]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2742
