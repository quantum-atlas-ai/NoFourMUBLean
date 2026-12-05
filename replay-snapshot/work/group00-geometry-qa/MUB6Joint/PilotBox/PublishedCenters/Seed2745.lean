import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2745
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2745

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2745 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9260070832461, -17507676182551, 7718532710417, 9749018302836, -8291990042657],
    ![17592186044416, -8351199068101, -17557564350801, 9285021640505, 8339617836551, -9308062102570],
    ![17592186044416, -8773383979791, 17558043216098, -9747763565123, -7847356195901, -8781725519698],
    ![17592186044416, 17584010427203, -17592185823969, -17584735008763, -17581867837370, 17582592198482],
    ![17592186044416, -8791542591266, 17507197096807, -7263241821452, -10251598150532, -8793000577973]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14957810601794, -1722290483130, 15808518672525, -14643826410891, 15515408823290],
    ![0, 15483619859267, -1103151797732, -14942335257807, 15489860688903, -14927993492631],
    ![0, 15248368547634, 1095503648090, 14644661665597, -15744967785168, -15243566076152],
    ![0, -536271495928, 2785010507, 511961417438, 602439350149, -580914282165],
    ![0, -15237906309179, 1727153622265, -16022806497753, 14296494157008, 15237065027659]]
  yr := Matrix.of ![
    ![-169574477912, 8837544995839, 8924215526489],
    ![8607008410923, 321507225578, -8928515636501],
    ![9140327596585, -187393216854, -8952934379731]]
  yi := Matrix.of ![
    ![-7607647187, 359650552053, -352042904866],
    ![5687411582298, -5444931002264, -242480580034],
    ![-4768801306121, 4693848389571, 74952916550]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2745
