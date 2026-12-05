import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2746
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2746

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2746 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17523766872269, 10611383119085, 7170735089379, -9335151009340, -8515386371271],
    ![17592186044416, 17592161356887, -8772003435014, -8779683017539, -8794701216401, -8837959732349],
    ![17592186044416, -17592185623765, 8250957540034, 9048983532583, -8247555834977, -9052385658290],
    ![17592186044416, -17592154331492, -17579849821613, -17589921065399, 17580951972319, 17588787201769],
    ![17592186044416, 17523759426223, -10102673446907, -7442300583440, -8795729956017, -8775241484275]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -1550033685989, -14031520164307, 16064419320327, 14911068555076, -15393934025106],
    ![0, 29472268472, -15249162782181, 15244742566960, -15236083497263, 15211031444012],
    ![0, 3847120784, 15537268405157, -15086447787614, -15539074379456, 15084406641129],
    ![0, -33403567558, -658703325376, -282288388700, 628599688483, 345795593150],
    ![0, 1550117864291, 14402117866706, -15940425710974, 15235489633161, -15247299653185]]
  yr := Matrix.of ![
    ![4168452890997, 8785748261000, 4637984892419],
    ![3930278908464, -10720046320, -3919558862144],
    ![4112643375047, 4184875593, -4116828250640]]
  yi := Matrix.of ![
    ![7803684435855, -5077426187199, -2726258248657],
    ![7862269995648, 16212569276, -7878482564925],
    ![7725596206406, -10148242929327, 2422646722920]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2746
