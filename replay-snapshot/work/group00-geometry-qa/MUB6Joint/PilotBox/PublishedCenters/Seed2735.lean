import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2735
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2735

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2735 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9329586020497, 17580284523097, -8817430309010, -8818836835031, -8206617402975],
    ![17592186044416, 10176531225096, -17559233834546, -8305041129882, -9263509326717, 7359067021633],
    ![17592186044416, 8871786091384, -17580278556360, -9274199980028, -8317505115229, 8708011515817],
    ![17592186044416, -9728435967413, 17559227865895, -8778067464104, -8776781259083, -7868129219712],
    ![17592186044416, -17582481372985, -17592186042502, 17582552838607, 17584446491644, -17584517959179]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14914551099765, -646997610732, 15222940995980, -15222126221341, 15560733935857],
    ![0, -14350025158375, -1076251348473, -15508426794885, 14955681354428, 15979021947305],
    ![0, 15191327176059, 647159719171, 14949054302925, -15501745659102, -15285795539053],
    ![0, 14657508091394, 1076348723654, -15245672875180, 15246413366807, -15734597306676],
    ![0, -584259009313, -259483622, 582104371159, 521777159208, -519363037432]]
  yr := Matrix.of ![
    ![4718938945083, 8690219824762, 4183027274571],
    ![-4075946330172, -106306586064, 4182252916236],
    ![-3825827809059, -110954351857, 3936782160915]]
  yi := Matrix.of ![
    ![-2663520503380, -4927265731926, 7590786235306],
    ![2408697672859, -9997249304888, 7588551632029],
    ![-7872369455086, 164507917993, 7707861537092]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2735
