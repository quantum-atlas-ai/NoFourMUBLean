import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2700
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2700

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2700 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10369229191066, -17514881711711, -8896693913218, 6303008312515, -7852847923068],
    ![17592186044416, -8359072559145, 17587543127686, -8878982947246, -9175733900396, -8765939765314],
    ![17592186044416, -17591277277729, -17592033794983, 17591945703406, -17560950007807, 17560129332697],
    ![17592186044416, -10227263873110, 17512064456992, -8775877274891, -7295524029724, -8805585323682],
    ![17592186044416, 8216198474503, -17584878122399, -8632577612467, 10137013580997, -9727942365049]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14211407242229, -1647400511753, 15176753514367, 16424283729701, -15742229490085],
    ![0, -15479370651686, 404149171894, -15187121901264, 15009694107825, 15252649273232],
    ![0, -178811519223, 73190009669, 91957543244, -1047876254452, 1061540220763],
    ![0, 14313912235693, 1677083264335, 15246933720502, -16008133524963, -15229795695567],
    ![0, 15555677177446, -507021934145, -15328522876849, -14377968058110, 14657835691657]]
  yr := Matrix.of ![
    ![8872722493033, 3746468237136, 4972995314247],
    ![81578436080, 3525605105959, -3607183542039],
    ![40790745577, 3892014447709, -3932805193286]]
  yi := Matrix.of ![
    ![-5212934756663, 7944743375806, -2731808619144],
    ![-113063890492, 8181117575032, -8068053684539],
    ![-10284919521053, 8174558191762, 2110361329291]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2700
