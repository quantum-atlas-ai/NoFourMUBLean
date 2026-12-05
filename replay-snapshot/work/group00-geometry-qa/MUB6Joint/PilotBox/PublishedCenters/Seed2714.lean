import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2714
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2714

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2714 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9896567539630, -17544067622136, -8793942176105, 7640108506325, -8790852292129],
    ![17592186044416, -8906160536648, 17591720216526, -8796664286011, -8685402174330, -8795679263953],
    ![17592186044416, -17592185898351, -17592186026555, 17592185812558, -17592185030447, 17592185098378],
    ![17592186044416, -9898355949730, 17544072845640, -8795770197064, -7645795820352, -8796336922911],
    ![17592186044416, 8907948800682, -17591725457892, -8797995197793, 8691088474388, -8801502663802]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14544516518430, -1300269622520, 15236521611728, 15846569087122, -15238304557900],
    ![0, -15171200160725, -128022048110, -15234950188975, 15298653499295, 15235518898515],
    ![0, 2266985161, 792742917, -2856181302, -5972926260, 5769379484],
    ![0, 14543299464489, 1300199141749, 15235466401190, -15843825803601, -15235139203827],
    ![0, 15170150229506, 127299785963, -15234181642640, -15295423856556, 15232155483727]]
  yr := Matrix.of ![
    ![8776578400207, 4116020206012, 4699587438196],
    ![-19520377943, 4115786460521, -4096266082577],
    ![-19847371986, 4117411472451, -4097564100465]]
  yi := Matrix.of ![
    ![-5047534762193, 7748785090269, -2701250328076],
    ![30954712037, 7750241702789, -7781196414825],
    ![-10125921908231, 7750799468929, 2375122439302]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2714
