import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2690
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2690

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2690 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9206436918546, -8316966578984, -8858194428432, 17585764671887, -8796352790342],
    ![17592186044416, -17527827599627, -17579128783963, 17574021990215, -17592076408639, 17532824757599],
    ![17592186044416, 10644071792683, 7507164953351, -8150772318279, -17575122228633, -10017528243538],
    ![17592186044416, -9477850128872, -8153073361559, -8739788306799, 17573982987156, -8795457234342],
    ![17592186044416, 7975856809946, 8949817726739, -9417452981122, -17584735066186, -7515672533793]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 14990881531324, -15502034600187, -15199256603185, 475279629637, 15235130042412],
    ![0, 1503419255925, 677673238518, -799225192792, 62108404753, -1443975706404],
    ![0, 14006739288413, -15909980646893, 15590058384654, 774653774242, -14461470800415],
    ![0, -14820774836559, 15588855140208, 15267649137103, -800082363577, -15235647077174],
    ![0, -15680265239102, 15145486868354, -14859225725781, -511959445054, 15905963541582]]
  yr := Matrix.of ![
    ![4290539318126, 8842608125859, 4459038600431],
    ![75698529957, -189776330818, 114077800861],
    ![4059231411475, -8938428432745, 4879197021269]]
  yi := Matrix.of ![
    ![2441851449908, 268164391971, -2710015841879],
    ![-10330983386196, -5369281308, 10336352667503],
    ![-7901786280766, 299482743783, 7602303536983]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2690
