import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2726
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2726

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2726 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10239988004413, -17542583357325, -9075009603338, 6689715677951, -7904296766117],
    ![17592186044416, -8301307230862, 17584885799141, -8846802129776, -9241268156005, -8787694326915],
    ![17592186044416, -17588301118388, -17592152075935, 17589342815273, -17564144891676, 17563069226310],
    ![17592186044416, -9939336968508, 17540766124564, -8790779603028, -7605211218251, -8797624379193],
    ![17592186044416, 7996771268929, -17583102534861, -8468937523547, 10128722543565, -9665639798501]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14304812319315, -1320143542440, 15070806565034, 16270608899778, -15716459603056],
    ![0, -15510425786554, 506755614186, -15205890368470, 14969434614913, 15240125925925],
    ![0, -369693914300, 34571064797, 316273849923, -992886723422, 1011735723001],
    ![0, 14515322609153, 1344073504199, 15238346491412, -15863346814186, -15234395790578],
    ![0, 15669609411015, -565256640742, -15419536537899, -14383809977083, 14698993744708]]
  yr := Matrix.of ![
    ![8879131396271, 3902005737672, 4811048910473],
    ![88746034794, 3634182584156, -3722928618951],
    ![64878617892, 4003707800653, -4068586418545]]
  yi := Matrix.of ![
    ![-5223446615641, 7919403221477, -2695956605836],
    ![-126706276838, 8142432306150, -8015726029312],
    ![-10296706065416, 8086180921310, 2210525144106]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2726
