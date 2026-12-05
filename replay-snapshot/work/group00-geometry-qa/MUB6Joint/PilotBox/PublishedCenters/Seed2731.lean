import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2731
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2731

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2731 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9355856102934, 9285007110035, 9775817527469, -9713476321469, -17583678257517],
    ![17592186044416, 17581117891755, -17557755074583, -17580944585388, 17557580103454, -17592184379655],
    ![17592186044416, -8769295786591, -8353701701565, -9235586619780, -8819224449165, 17585622512686],
    ![17592186044416, -8269599046371, 8339705994761, 7728332251949, -7807086991997, -17583538252757],
    ![17592186044416, -8778553000275, -9305442373063, -8279804618666, -8809978385240, 17581592332827]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 14898085997957, 14942344286890, -14625949592795, -14667426071865, -547054620188],
    ![0, 623941902382, 1100112068063, -628806255435, -1102901052741, 7653337731],
    ![0, 15250720023285, -15482269785229, 14972940579922, -15221901653098, 480510835120],
    ![0, -15527354618015, -15489813224900, 15803730269301, 15764973914369, -551536340755],
    ![0, -15245393305609, 14929626655176, -15521915000993, 15227254863335, 610426788092]]
  yr := Matrix.of ![
    ![4904067516451, 8660783026737, 4027335501228],
    ![8936807715974, -89449528974, -8847358187000],
    ![-3889327027557, 8755000076471, -4865673048914]]
  yi := Matrix.of ![
    ![-7242719261626, -356288754709, 7599008016335],
    ![-4507296157435, -157552047244, 4664848204680],
    ![-2458008059549, -205403275872, 2663411335421]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2731
