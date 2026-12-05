import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2706
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2706

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2706 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 17565404924429, -9648983693591, -7890245461555, -8771803317617, -8846558496083],
    ![17592186044416, -17562627121931, 10139451356529, 7916415180741, -9305263526024, -8780161933730],
    ![17592186044416, -17563233486476, 9170200589975, 7889458729915, -8276153569770, -8812458308060],
    ![17592186044416, 17560282008690, -9671664891170, -7915628466892, -8820151022867, -8745023672177],
    ![17592186044416, -17592012369127, -17581189406159, -17592186026626, 17581185391862, 17592016365633]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -970339972483, -14709932817731, 15723518574981, -15249277896950, 15206032112183],
    ![0, -1019381379732, -14376249024343, 15710359019051, 14929738126725, -15244466741701],
    ![0, 1008880231178, 15013075333221, -15723913341478, -15523862016616, 15225819793694],
    ![0, 1059011613073, 14695030046048, -15710755417722, 15221364779650, -15264651021049],
    ![0, -78170492037, -621923537195, 791165168, 622037007191, 77265856873]]
  yr := Matrix.of ![
    ![4365755331743, 8634607345335, 4591823367339],
    ![4263991036868, -134080065637, -4129910971231],
    ![4191716890917, -164360540189, -4027356350729]]
  yi := Matrix.of ![
    ![7484568368121, -4824663735784, -2659904632337],
    ![7351507767982, -9903462383124, 2551954615142],
    ![7482376781621, 258356765700, -7740733547321]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2706
