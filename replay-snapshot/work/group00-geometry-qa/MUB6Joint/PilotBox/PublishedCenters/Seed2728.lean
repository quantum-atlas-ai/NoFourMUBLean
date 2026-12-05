import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2728
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2728

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2728 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9078083109979, -8463532102582, -8842652220476, 17589144209175, -8797062820554],
    ![17592186044416, -17557521169246, -17584629641914, 17581916996018, -17592135317226, 17560183087953],
    ![17592186044416, 10419002133567, 7565027902458, -8305948063370, -17570359707176, -9699908309894],
    ![17592186044416, -9553679043883, -8053230833590, -8760208622778, 17569730977898, -8794798522063],
    ![17592186044416, 8178095145126, 8944178631211, -9265294133809, -17588566207087, -7860599479858]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15068955400745, -15422504147184, -15208304031977, 327132710342, 15234720068074],
    ![0, 1103838852735, 515567821020, -601002967125, 42246913936, -1060650620566],
    ![0, 14174956943923, -15882548997449, 15507941081586, 876053412626, -14676402440686],
    ![0, -14772008209712, 15640667599635, 15255941619800, -888573680472, -15236027329250],
    ![0, -15575742987691, 15148817723979, -14954575702284, -356859356432, 15738360322429]]
  yr := Matrix.of ![
    ![4311412494779, 8829239826554, 4451533723083],
    ![52915076714, -134493196353, 81578119640],
    ![4154353871602, -8896966143949, 4742612272347]]
  yi := Matrix.of ![
    ![2465204756512, 198941760415, -2664146516927],
    ![-10281304976327, -2828917631, 10284133893958],
    ![-7825305545548, 219980612819, 7605324932730]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2728
