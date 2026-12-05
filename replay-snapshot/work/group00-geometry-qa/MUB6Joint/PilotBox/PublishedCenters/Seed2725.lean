import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2725
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2725

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2725 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9217432437140, -8325730674652, -8835928681442, 17585319434791, -8798413685973],
    ![17592186044416, -17541710516941, -17579855173956, 17576426753700, -17592139223238, 17545092116019],
    ![17592186044416, 10301421537170, 7765286948275, -8185096179596, -17585002037406, -9888796312858],
    ![17592186044416, -9246502630740, -8381741115047, -8754470337000, 17584393051976, -8793865013606],
    ![17592186044416, 8112038003235, 8929853970964, -9393117600079, -17584757270539, -7656203147998]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 14984123233880, -15497329400722, -15212211350025, 491477565829, 15233939951038],
    ![0, 1331691391119, 658560463485, -744467859044, 40587825402, -1286371820961],
    ![0, 14260635474441, -15785605101873, 15572065063828, 502705844176, -14549801280572],
    ![0, -14966201886954, 15467107864811, 15259235201672, -523575032793, -15236566146735],
    ![0, -15610248212486, 15157266174301, -14874621056432, -511196202614, 15838799297230]]
  yr := Matrix.of ![
    ![4314044366483, 8835209140441, 4442932537492],
    ![67945972760, -158963022382, 91017049622],
    ![4076064626233, -8915404211210, 4839339584976]]
  yi := Matrix.of ![
    ![2448041639639, 246036378915, -2694078018555],
    ![-10300783937765, -4230669371, 10305014607135],
    ![-7860044919573, 266818244701, 7593226674872]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2725
