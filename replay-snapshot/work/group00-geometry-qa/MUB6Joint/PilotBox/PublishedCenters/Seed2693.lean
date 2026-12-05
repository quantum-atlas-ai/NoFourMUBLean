import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2693
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2693

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2693 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10496692970107, -17534095168822, -9239605350787, 6389231766486, -7704410261400],
    ![17592186044416, -8457745973185, 17589498493631, -8865126541182, -9066143727373, -8792668296308],
    ![17592186044416, -17582590866860, -17592118028281, 17585315081744, -17551707068267, 17548914837248],
    ![17592186044416, -10035054454427, 17532768280458, -8776800826712, -7514762166935, -8798336876800],
    ![17592186044416, 7986512279948, -17588239621402, -8295968407479, 10151195151674, -9845685447156]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14117522676187, -1428466461647, 14970461007700, 16390934300871, -15815406170737],
    ![0, -15425678036133, 307494006283, -15195214418697, 15076141672721, 15237256775826],
    ![0, -580954585121, 48919325340, 491633295395, -1192723275149, 1233125239535],
    ![0, 14449314582984, 1444661290795, 15246402102450, -15906393664050, -15233984312178],
    ![0, 15674840714457, -372608160771, -15513281986848, -14367959034392, 14579008467554]]
  yr := Matrix.of ![
    ![8846218867415, 3879949860475, 4866017316525],
    ![54401810850, 3515864489050, -3570266299900],
    ![26857698350, 3986749006153, -4013606704503]]
  yi := Matrix.of ![
    ![-5180472182529, 7884186493744, -2703714311216],
    ![-74845403270, 8145022641186, -8070177237916],
    ![-10248088363459, 8052753024760, 2195335338699]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2693
