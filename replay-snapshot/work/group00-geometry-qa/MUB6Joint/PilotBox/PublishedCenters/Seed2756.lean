import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2756
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2756

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2756 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17523305924520, 17592130502057, -17592070835871, 17523236344008, -17592176130090],
    ![17592186044416, 10352931858097, -8798488762522, -17588916267634, -10089382108387, 8531669236029],
    ![17592186044416, 7710264312785, -8792845127925, -17589832056471, -7435358440220, 8515585267415],
    ![17592186044416, -9094335211581, -8755388370320, 17588294585246, -8815943439778, -8514813607983],
    ![17592186044416, -9037741079197, -8837594285706, 17590338530314, -8774738400039, -8532450809787]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 1555236090442, -44206559734, 63667315465, -1556019875642, -18676970531],
    ![0, 14223284141257, 15233896590076, 339167143930, -14411432215165, -15384915660098],
    ![0, -15812553052823, -15237154733665, -287781247615, 15943665033072, 15393824001031],
    ![0, -15059152595042, 15258708474383, -370004599914, -15223802123254, 15394250843826],
    ![0, 15093185416165, -15211243771060, 254951388134, 15247589180989, -15384482214228]]
  yr := Matrix.of ![
    ![4168600424047, 8778253666281, 4645331954088],
    ![-4630249760153, 8789628749826, -4159378989674],
    ![-8683990841459, -13133748204, 8697124589664]]
  yi := Matrix.of ![
    ![7798840765135, -383914484579, -7414926280555],
    ![2741811753625, -395673458621, -2346138295004],
    ![5242200805520, -19804350149, -5222396455371]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2756
