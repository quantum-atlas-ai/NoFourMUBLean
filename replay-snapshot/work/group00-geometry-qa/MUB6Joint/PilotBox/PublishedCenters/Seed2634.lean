import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2634
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2634

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2634 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8965116899453, -8565751747048, -8863434116618, 17591198443119, -8789081724416],
    ![17592186044416, -17512583763488, -17580384328775, 17575933585858, -17592063121264, 17516911583253],
    ![17592186044416, 10824561044081, 7498263324828, -8180234337141, -17572502933878, -10162273142306],
    ![17592186044416, -9513639688686, -8102273410213, -8748174048297, 17571772654478, -8799871551697],
    ![17592186044416, 7574593263130, 9157960116793, -9376277128218, -17590591086872, -7357871209249]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15136435802410, -15365965860605, -15196201679424, 186405890886, 15239325846732],
    ![0, 1671651802311, 644279965466, -756021432807, 65764419044, -1625674754013],
    ![0, 13867728293571, -15914177859157, 15574619610469, 831955804235, -14360125849118],
    ![0, -14797826519297, 15615318613704, 15262845758313, -847239990008, -15233097862712],
    ![0, -15877989378995, 15020545140593, -14885242256551, -236886124157, 15979572619111]]
  yr := Matrix.of ![
    ![4183255613772, 8858758688536, 4550171742108],
    ![108698593788, -257506887944, 148808294157],
    ![4152151916642, -8989880159595, 4837728242953]]
  yi := Matrix.of ![
    ![2445391318741, 288287285227, -2733678603968],
    ![-10388173208864, -7750258843, 10395923467707],
    ![-7958927972210, 316874844244, 7642053127966]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2634
