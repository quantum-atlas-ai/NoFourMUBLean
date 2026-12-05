import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2748
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2748

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2748 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8128844747091, -17574512048400, 8988030907106, -9667685873868, 8790825717837],
    ![17592186044416, -9479712718345, -17558391496840, 8849942548471, -7909215943137, 8505191565434],
    ![17592186044416, -8787293693132, 17557623910822, -9736001948141, -8792568532368, -7833945781596],
    ![17592186044416, 17574372944439, -17592185336998, -17562091800408, 17563030833076, -17575312684525],
    ![17592186044416, -8770707830288, 17575278926999, -8132065751444, -8785746528118, -9478944861565]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15601502905138, -788375597032, 15122840680053, -14697648099800, -15238319888359],
    ![0, -14819583550121, -1089907273606, -15204062835640, 15713984631091, 15399569028276],
    ![0, -15240356930597, 1102203441962, 14652483608151, 15237314344232, -15751644463749],
    ![0, -791470423392, 4988993306, 1028562791175, -1012401984275, 770320623186],
    ![0, 15249907998971, 771090435370, -15599824243738, -15241248891249, 14820074700647]]
  yr := Matrix.of ![
    ![8815355877225, 8854872268464, -78042101273],
    ![11661633862, -8900511074966, 8888849441104],
    ![41314497480, -8833380457556, 8792065960076]]
  yi := Matrix.of ![
    ![236675126051, -233495686702, -3179439349],
    ![4776969691791, 292560843230, -5069530535021],
    ![-5373026435597, 133381004845, 5239645430753]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2748
