import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2346
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2346

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2346 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9728746711818, -17560470178431, -8771506856709, 6970849807732, -7959805528826],
    ![17592186044416, -8924846456135, 17590771210665, -8860094551894, -8633809392267, -8764206854785],
    ![17592186044416, -17592184849160, -17592010838086, 17592036497438, -17567686847490, 17567659992882],
    ![17592186044416, -9723567469795, 17561035407984, -8757862545902, -7855050650992, -8816740785710],
    ![17592186044416, 8919666018856, -17591511646548, -8794758587349, 9493511038602, -9619092867977]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14657301840333, -1055886799705, 15249448425568, 16152159693966, -15688419479495],
    ![0, -15160215221287, -223109917705, -15198149043645, 15327829109151, 15253645073486],
    ![0, -6484932083, 78514291753, -72537536216, -928110257383, 928618433929],
    ![0, 14660738231129, 1046444083977, 15257288535268, -15741130489634, -15223340360740],
    ![0, 15163263762575, 154038341680, -15236050380975, -14810748056101, 14729496332820]]
  yr := Matrix.of ![
    ![8772661607289, 3888356859737, 4931167577389],
    ![-24731027394, 3741751645206, -3717020617812],
    ![-56067704769, 4037875076180, -3981807371411]]
  yi := Matrix.of ![
    ![-5055325917859, 7710175397383, -2654849479525],
    ![35419291225, 7930205437382, -7965624728607],
    ![-10126292095341, 7944335891341, 2181956204000]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2346
