import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2687
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2687

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2687 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10195647948881, -17545391060583, -9046624072772, 6535270873008, -7731089732950],
    ![17592186044416, -8452032594976, 17589337187537, -8863215891446, -9087222949219, -8779051796313],
    ![17592186044416, -17588789430193, -17592101405006, 17590107331130, -17552558379583, 17551155839236],
    ![17592186044416, -9916709139688, 17543758133913, -8779937155755, -7637652725280, -8801645157606],
    ![17592186044416, 8169697171559, -17587788900277, -8492516255573, 10149977136658, -9831555196784]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14336449097452, -1282287936683, 15087862761415, 16333255781924, -15802381509204],
    ![0, -15428809248766, 316586677642, -15196328960738, 15063445452238, 15245106079624],
    ![0, -345682226452, 54570846742, 270432802500, -1180128871213, 1200807448422],
    ![0, 14530791088588, 1304438714589, 15244596202010, -15847752858666, -15232073146520],
    ![0, 15580149484083, -393308302290, -15406562805187, -14368819504283, 14588541127677]]
  yr := Matrix.of ![
    ![8852564755919, 3847180684829, 4892440603668],
    ![60901029286, 3556650010397, -3617551039683],
    ![29783974587, 3983037172684, -4012821147271]]
  yi := Matrix.of ![
    ![-5183821978316, 7869670663398, -2685848685082],
    ![-84723198910, 8135572155001, -8050848956091],
    ![-10255257475667, 8090804092505, 2164453383161]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2687
