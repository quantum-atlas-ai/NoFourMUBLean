import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2738
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2738

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2738 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 17582742801634, -9309757553978, -8246711118807, -8777900414712, -8840559758554],
    ![17592186044416, -17556550174258, 10221048117682, 7774928792969, -9303366955596, -8728245825213],
    ![17592186044416, -17581455235993, 8827613083599, 8299917192632, -8282115609612, -8856145475041],
    ![17592186044416, 17555161657418, -9749661938250, -7828219971334, -8810460284898, -8759005507352],
    ![17592186044416, -17592085093216, -17581427753469, -17592100939876, 17581657220401, 17591770521744]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -576337915569, -14926936192920, 15539522693580, -15245769056717, 15209520471625],
    ![0, -1119176393645, -14318351343551, 15780858407755, 14930920035647, -15274250706205],
    ![0, 614362764260, 15217038380303, -15511169666302, -15520682035606, 15200450557344],
    ![0, 1140749316581, 14643397894997, -15754490848699, 15226976042195, -15256632405073],
    ![0, -59597771627, -615148738829, -54720586334, 608555014481, 120912082309]]
  yr := Matrix.of ![
    ![4323481247978, 8694497219557, 4574207576881],
    ![4233829923609, -79279168799, -4154550754810],
    ![4139580793808, -103779233513, -4035801560294]]
  yi := Matrix.of ![
    ![7595305479719, -4922166943648, -2673138536071],
    ![7473532915151, -9998573171000, 2525040255850],
    ![7605455439214, 162914191775, -7768369630989]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2738
