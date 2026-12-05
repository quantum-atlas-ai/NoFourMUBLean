import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2692
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2692

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2692 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9099864173196, -17539558036830, -7898158902642, 7901412431365, -9155745709504],
    ![17592186044416, -8878587397411, 17591859754020, -8806157033622, -8769574527479, -8729726839923],
    ![17592186044416, -17560229992086, -17592084342080, 17562364270038, -17588448309772, 17586212329484],
    ![17592186044416, -9952377536353, 17539713453784, -8791968954311, -7557797578752, -8829755428784],
    ![17592186044416, 9699144708238, -17592116873310, -9658265423879, 8422221940223, -8463170395688]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -15055812228197, -1359747658210, 15719545024267, 15717909893202, -15021895031062],
    ![0, -15187353148191, -107145771005, -15229465129168, 15250559741476, 15273404306888],
    ![0, 1059873787951, 59819081331, -1023899930580, 362623600754, -458416539457],
    ![0, 14506384497705, 1357741426226, 15237660310159, -15885990859243, -15215795374847],
    ![0, 14676907090733, 49332921658, -14703840274678, -15445102376190, 15422702638477]]
  yr := Matrix.of ![
    ![8803307451618, 3903708201017, 4885170391781],
    ![6844341000, 4270505903570, -4277350244570],
    ![-18084051063, 4005946922485, -3987862871422]]
  yi := Matrix.of ![
    ![-5067757211071, 7781527748044, -2713770536973],
    ![-11369721818, 7709327698575, -7697957976757],
    ![-10157226111861, 7935653149085, 2221572962777]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2692
