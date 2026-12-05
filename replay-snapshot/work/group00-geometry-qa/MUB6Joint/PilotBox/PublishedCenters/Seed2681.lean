import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2681
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2681

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2681 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9701607318436, -17508870857497, -8312464486355, 8284959169567, -9757417188567],
    ![17592186044416, -8621993278600, 17589856803665, -8722148087438, -9045485325486, -8792416156556],
    ![17592186044416, -17580964464939, -17592113621739, 17584481726222, -17559396199781, 17555806515822],
    ![17592186044416, -10201543000856, 17509653308260, -8826909042972, -7277824380505, -8795562928342],
    ![17592186044416, 9110707381544, -17590711677104, -9315146153873, 8005560691789, -7802596286772]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14675279392919, -1710102662659, 15504449167398, 15519164326082, -14638231437903],
    ![0, -15334478854044, 286264646640, -15277733554495, 15088545491457, 15237402270442],
    ![0, 628250192108, -50479116192, -520588360913, 1073599050141, -1130781765145],
    ![0, 14332254889689, 1702072514876, 15217446782179, -16016188126638, -15235586060107],
    ![0, 15049253165165, -227755382666, -14923574034169, -15665120741042, 15767196992712]]
  yr := Matrix.of ![
    ![8841311872449, 4176431488668, 4574442683298],
    ![41403858149, 4520222471406, -4561626329555],
    ![67950820548, 4085855542564, -4153806363112]]
  yi := Matrix.of ![
    ![-5121648194920, 7888827000668, -2767178805747],
    ![-74614926667, 7630589983859, -7555975057192],
    ![-10213603639932, 7760904323888, 2452699316043]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2681
