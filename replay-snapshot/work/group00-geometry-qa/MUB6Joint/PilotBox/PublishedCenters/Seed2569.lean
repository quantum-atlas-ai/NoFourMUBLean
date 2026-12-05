import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2569
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2569

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2569 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17550250941612, -7489847095900, 6371154326454, -9364956843888, 10441714510529],
    ![17592186044416, -17531118023197, -10043091466980, 11208703674084, -8126980622682, 6900300394358],
    ![17592186044416, 17536238149105, -8796627003930, -9984566908483, -8827654834757, -7519575446351],
    ![17592186044416, -17592183597723, 17530101839437, -17529380390681, 17577321172943, -17578045068392],
    ![17592186044416, 17545128369011, -8792722317043, -7658096745791, -8849914916033, -9836580434561]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -1213961164033, -15918140604398, 16397969458742, 14892366941943, -14158234632254],
    ![0, -1464551357269, 14443729560166, -13559128724513, -15602474027535, 16182424549151],
    ![0, 1401913477792, 15234971715598, 14484247770298, -15217014159806, -15904118803882],
    ![0, -9278219790, 1476664931634, -1485204679550, 723042325571, -705224357866],
    ![0, 1285877263300, -15237225603000, -15837883824977, 15204078919827, 14585153244850]]
  yr := Matrix.of ![
    ![15415078935, 8784515739786, 8792255225694],
    ![7874442034995, -8617741913667, 743299878673],
    ![9478552549268, -8829584861999, -648967687269]]
  yi := Matrix.of ![
    ![1261092755, -333086191093, 331825098338],
    ![6368187733701, -817126828871, -5551060904829],
    ![-3567847586619, -939112667111, 4506960253731]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2569
