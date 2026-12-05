import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2772
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2772

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2772 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9801368312871, -17575172788845, 8211964933378, -8868084152819, -9162262349002],
    ![17592186044416, -9231465144715, 17585469467385, -8344304241490, -8823248428394, -8778637697201],
    ![17592186044416, -17586794821092, -17592132976972, -17591952068260, 17592098485755, 17586595336152],
    ![17592186044416, -9456835620384, 17574391668121, -8126450728090, -8772149480798, -8811141883266],
    ![17592186044416, 8881541228904, -17584741414106, 8258556060046, -8720802468161, -8426739451100]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14608839413752, -773505826474, 15557912512748, -15193488515804, 15017921243282],
    ![0, -14975481999030, -486079657063, 15487336651174, 15219569540305, -15245344535386],
    ![0, -435497120706, -43210437231, 90731744152, -55503953244, 443479767030],
    ![0, 14834192592466, 791054559944, -15602750026366, -15249078769155, 15226581643110],
    ![0, 15185625941021, 511741360824, -15533230881707, 15278501697898, -15442638118036]]
  yr := Matrix.of ![
    ![4386940555376, 4489956247553, 8715289241486],
    ![4276095067646, -4194677374321, -81417693325],
    ![4302563590272, -4237793616018, -64769974254]]
  yi := Matrix.of ![
    ![7579829250905, -2633132095886, -4946697155019],
    ![7557089053896, -7690617041695, 133527987799],
    ![7459214229281, 2566413233004, -10025627462285]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2772
