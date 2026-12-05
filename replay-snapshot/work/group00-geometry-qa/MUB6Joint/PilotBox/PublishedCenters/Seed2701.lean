import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2701
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2701

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2701 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9110356354688, -8394472812743, -8862752480759, 17588046248104, -8812650644330],
    ![17592186044416, -17513380336310, -17564119220887, 17555744336997, -17592119258761, 17521688434545],
    ![17592186044416, 10881751727825, 7081628837417, -7850412176016, -17568339906775, -10136814526866],
    ![17592186044416, -9599573773259, -8034968490974, -8742292510149, 17567526237199, -8782877507233],
    ![17592186044416, 7749372692017, 9319745642771, -9692473214489, -17587299364183, -7381531800532]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15049465668652, -15460201681009, -15196599234241, 381626775649, 15225708470949],
    ![0, 1663285608994, 993340735005, -1131746701050, 48474806654, -1573354449603],
    ![0, 13822897277898, -16103898373698, 15743444301931, 915665190639, -14378108396769],
    ![0, -14742224838643, 15650057225787, 15266215362307, -931145384274, -15242902365176],
    ![0, -15793423716901, 14920702093916, -14681313728947, -414621388668, 15968656740599]]
  yr := Matrix.of ![
    ![4214782680717, 8827917771945, 4549485591754],
    ![50261062953, -129490733165, 79229670212],
    ![4020217773608, -8892891241920, 4872673468312]]
  yi := Matrix.of ![
    ![2396995794543, 329833783414, -2726829577957],
    ![-10283162249173, -4624567841, 10287786817014],
    ![-7895944510916, 352524809079, 7543419701837]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2701
