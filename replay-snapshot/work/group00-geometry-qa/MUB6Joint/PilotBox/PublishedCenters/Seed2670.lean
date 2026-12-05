import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2670
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2670

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2670 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10208828422596, -17545665202824, -9074920165403, 6664061003377, -7844490102162],
    ![17592186044416, -8645554334657, 17591902650312, -8859389172141, -8895528619995, -8783616567935],
    ![17592186044416, -17588181616978, -17592100060963, 17589746434153, -17561084921154, 17559434120526],
    ![17592186044416, -9909956377585, 17545112877150, -8770729097641, -7654042424064, -8802571022277],
    ![17592186044416, 8342677862208, -17591436308092, -8476894043385, 9854408917420, -9720942472568]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14327066414984, -1278531349542, 15070860420457, 16281133276422, -15746395932353],
    ![0, -15321207526427, 99854710832, -15198560238322, 15177436555367, 15242476498550],
    ![0, -375336155392, 55002421780, 292967922379, -1045612841042, 1072978652276],
    ![0, 14535397291293, 1286088624241, 15249895767419, -15839843572207, -15231538110746],
    ![0, 15488212805510, -162414407310, -15415163871934, -14573113418540, 14662478892274]]
  yr := Matrix.of ![
    ![8816405984449, 3903131083935, 4872648976032],
    ![21770159880, 3627036474520, -3648806634400],
    ![-4582973655, 4017153476321, -4012570502666]]
  yi := Matrix.of ![
    ![-5129133337432, 7814737714133, -2685604376701],
    ![-30588646814, 8050306001377, -8019717354563],
    ![-10198539230795, 7993194875954, 2205344354841]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2670
