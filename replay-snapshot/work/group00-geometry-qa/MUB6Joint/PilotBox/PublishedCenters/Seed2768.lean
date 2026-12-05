import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2768
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2768

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2768 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8088768110209, -17567706274238, 9952434836334, -9142864338631, 7254717842329],
    ![17592186044416, -9484216467557, -17545256549438, 7302136500568, -8406466477720, 10541616949732],
    ![17592186044416, -8796856228661, 17546974922645, -7671412990363, -8805766180982, -9865125567055],
    ![17592186044416, 17573708904639, -17592184075170, -17587242567668, 17586820723133, -17573289029350],
    ![17592186044416, -8796054142629, 17565985931786, -9588101823287, -8823909770215, -7950106240071]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -15622318658913, -927742466119, -14506345185810, 15029738570805, 16026667740037],
    ![0, 14816701651105, -1284127110427, 16005118317226, -15453683417888, -14084009440016],
    ![0, 15234839359626, 1260428849804, -15831438107533, -15229691125798, 14565861023900],
    ![0, 806080117817, -8323861920, -417023605261, 434449851789, -815182502425],
    ![0, -15235302469636, 959764588662, 14749688581378, 15219186121092, -15693336821496]]
  yr := Matrix.of ![
    ![8776663947858, 8738090185210, 77431911347],
    ![498571866581, -8662631453295, 8164059586713],
    ![-484747882850, -8762858305826, 9247606188676]]
  yi := Matrix.of ![
    ![271662516753, -275772437790, 4109921037],
    ![-5423790959583, -490620000322, 5914410959905],
    ![4684914577655, -664621688240, -4020292889415]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2768
