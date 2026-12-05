import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2723
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2723

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2723 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8921585071666, -8651998725886, -8813753372568, 17591584988964, -8796433863260],
    ![17592186044416, -17506847798496, -17570921513540, 17569075232323, -17592176784679, 17508684819976],
    ![17592186044416, 10377137025929, 7881004517424, -8021683326837, -17591341460997, -10237302799935],
    ![17592186044416, -8952652447658, -8656791479996, -8778223692130, 17591253176627, -8795771601260],
    ![17592186044416, 7411762247475, 9406521157582, -9547600885205, -17591505964331, -7271362599937]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15162134731969, -15317569254572, -15225070157766, 145421447559, 15235083232810],
    ![0, 1730690608291, 864712082936, -901446228184, 18049873418, -1712006336461],
    ![0, 14205633986783, -15728152390465, 15656870901470, 172381623030, -14306734120818],
    ![0, -15143811408387, 15314861118966, 15245582922023, -181167042085, -15235465590516],
    ![0, -15954647918655, 14866148443135, -14775937437543, -154685901922, 16019122814985]]
  yr := Matrix.of ![
    ![4127617335454, 8854544862434, 4610023846528],
    ![120402629870, -239545162492, 119142532622],
    ![4154199558525, -8976914143362, 4822714584837]]
  yi := Matrix.of ![
    ![2424387607000, 330470562202, -2754858169202],
    ![-10363551515010, -8803946913, 10372355461922],
    ![-7944071563690, 332857694192, 7611213869499]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2723
