import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2683
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2683

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2683 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9186736930091, -8342042950468, -8853519005661, 17586368467349, -8796255625545],
    ![17592186044416, -17504578353350, -17573880387634, 17568128574275, -17592083604659, 17510227726952],
    ![17592186044416, 10683260527309, 7576122231454, -8044395008009, -17582909527619, -10224264267551],
    ![17592186044416, -9308552618140, -8330693394739, -8739062698905, 17581964420773, -8795841753405],
    ![17592186044416, 7724421329855, 9078308456972, -9523337906117, -17585525800260, -7286052124867]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15002962187470, -15488554781964, -15201980497216, 452386949381, 15235186142329],
    ![0, 1753495506916, 802332812785, -919710943219, 60035556371, -1696152932853],
    ![0, 13976872122438, -15877259894435, 15645213925558, 571228820091, -14316054973652],
    ![0, -14927687629927, 15494662222333, 15268064480017, -599613982508, -15235425089915],
    ![0, -15805642186897, 15068819641280, -14791586965139, -484037343334, 16012446854090]]
  yr := Matrix.of ![
    ![4235730865063, 8852128890288, 4504326289065],
    ![98704953839, -229456953616, 130751999777],
    ![4040803634065, -8968509493750, 4927705859684]]
  yi := Matrix.of ![
    ![2426672521660, 317493001579, -2744165523240],
    ![-10363286197386, -7797550974, 10371083748360],
    ![-7949560893411, 346206752561, 7603354140851]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2683
