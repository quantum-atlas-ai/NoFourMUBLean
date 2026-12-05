import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2741
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2741

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2741 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9155458047223, 17589033711731, -8722315949599, -8473964593938, -8829481165387],
    ![17592186044416, 9528752880939, -17564603459174, -8746910772940, 8960339436537, -9769764129779],
    ![17592186044416, 9231272459642, -17587638658151, -8862307304114, 7405584203571, -7779096745364],
    ![17592186044416, -9604827957724, 17562946030617, -8852835985183, -7926797769613, -8770670362513],
    ![17592186044416, -17591925380050, -17591923669439, 17592183967420, -17557347320974, 17556826358626]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -15022070355543, -333020883636, -15277637719776, 15416774431833, 15215954527122],
    ![0, -14788099213737, -984741155489, 15263569757811, 15139264414210, -14629993802795],
    ![0, 14975600775835, 399970313470, -15196858855329, -15957516486758, 15778804252782],
    ![0, 14738802180770, 1013872056511, 15202378262653, -15705122952113, -15249929547820],
    ![0, 95766612675, -96080330855, 8548554640, 1106600592828, -1114835429288]]
  yr := Matrix.of ![
    ![8736477179533, 4498958116704, 4356750748179],
    ![-22240979325, 4317995891617, -4295754912292],
    ![-55199533658, 4682555758536, -4627356224878]]
  yi := Matrix.of ![
    ![-4960489867130, 7623842662961, -2663352795831],
    ![-10050339941119, 7376291113682, 2674048827438],
    ![102794241829, 7348649023792, -7451443265622]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2741
