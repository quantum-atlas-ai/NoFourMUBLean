import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2702
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2702

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2702 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 17552069894904, -9825127349725, -7705746234337, -8776850640854, -8836531714404],
    ![17592186044416, -17576189850351, 9870437322727, 8149670584922, -9251113272644, -8784990829069],
    ![17592186044416, -17550332398489, 9395459144344, 7705847356217, -8328568977413, -8814591169075],
    ![17592186044416, 17574320950960, -9449583512116, -8149771707098, -8819025252879, -8748126523283],
    ![17592186044416, -17592054641440, -17583371649646, -17592186044120, 17583372099375, 17592054191414]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -1187371982896, -14592870943822, 15814755287179, -15246373426146, 15211861065684],
    ![0, -750040109428, -14562262079755, 15590634341765, 14963352332885, -15241684485467],
    ![0, 1212782966528, 14873142145771, -15814706015100, -15495804225977, 15224585128778],
    ![0, 792624081131, 14838813337625, -15590581481892, 15222017061166, -15262872998030],
    ![0, -67994955335, -556822459820, -102131951, 556808258073, 68111289034]]
  yr := Matrix.of ![
    ![4402855355715, 8607752710455, 4581577978246],
    ![4312785963114, -165783917227, -4147002045887],
    ![4249086433278, -191339686310, -4057746746968]]
  yi := Matrix.of ![
    ![7404135804235, -4776954305246, -2627181498989],
    ![7285125134377, -9856970156032, 2571845021655],
    ![7403243831317, 303916460198, -7707160291514]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2702
