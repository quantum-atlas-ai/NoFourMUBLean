import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2719
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2719

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2719 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9009236514036, -8556796273394, -8825015583523, 17590529067556, -8791666741019],
    ![17592186044416, -17505819369211, -17580833278556, 17578702106345, -17592150136634, 17507914633640],
    ![17592186044416, 10434651075045, 8026537103078, -8223822313692, -17590483229981, -10239068678866],
    ![17592186044416, -9018650228126, -8598013780474, -8765252799866, 17590210542948, -8800479778897],
    ![17592186044416, 7506868991912, 9116920184931, -9356797453679, -17590292288306, -7268885479273]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15110217313312, -15370954666414, -15218544929524, 241447602587, 15237834680039],
    ![0, 1741062329129, 631910636853, -688652363490, 35544218509, -1719864821001],
    ![0, 14163441204856, -15654383154703, 15551648027594, 244764288893, -14305470366640],
    ![0, -15104600553608, 15347936957524, 15253044062606, -263633981315, -15232746485206],
    ![0, -15910120293688, 15045490226741, -14897494797185, -258122128675, 16020246992807]]
  yr := Matrix.of ![
    ![4176199784205, 8870509500097, 4545476760114],
    ![148159979165, -306400091365, 158240112200],
    ![4165192066827, -9027571662919, 4862379596092]]
  yi := Matrix.of ![
    ![2453060541759, 300623549371, -2753684091129],
    ![-10422209629961, -10048095584, 10432257725546],
    ![-7978632759142, 313022092065, 7665610667077]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2719
