import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2754
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2754

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2754 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9793429058198, -9322216290832, 9268305341918, -17592048982300, -9739655171400],
    ![17592186044416, -17555943679570, 17583208624524, -17581788002649, -17592059880369, 17554396893648],
    ![17592186044416, -9234178287849, -8823227268424, -8346704773893, 17585538395126, -8773614109376],
    ![17592186044416, -8870436598407, -8751342503589, -8729250195553, 17591715965895, -8832872712763],
    ![17592186044416, 8274943463212, -8278608606096, 7797251585761, -17585331542768, -7800440944526]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 14614162894377, 14919158597196, -14952709651107, 69443687195, -14650055527662],
    ![0, 1128650229750, 561946872756, -604764790019, 66625722165, -1152458034651],
    ![0, 14973809173673, -15219581807365, -15486043046525, 483579543499, 15248236136718],
    ![0, -15192115204111, 15261029264313, 15273676729746, -128604807915, -15213985982032],
    ![0, -15524507093689, -15522552926900, 15769840757905, -491044144943, 15768263407627]]
  yr := Matrix.of ![
    ![4744808191569, 4193994323710, 8653383529137],
    ![8774731771122, -8674732947419, -99998823703],
    ![-4058170723250, -4693777814411, 8751948537661]]
  yi := Matrix.of ![
    ![-7246327246128, 7601648782437, -355321536309],
    ![-4805054778894, 4967802557939, -162747779046],
    ![-2460595830577, 2685923410360, -225327579783]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2754
