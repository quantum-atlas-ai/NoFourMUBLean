import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2773
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2773

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2773 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9367564999206, -17575049212155, -9240274856133, -8722093300022, 8577666324688],
    ![17592186044416, -9240274856133, 17585481232909, -8806053748050, -8768516150827, -8362822522315],
    ![17592186044416, -17591894681404, -17592149893819, 17584879532016, 17592092376943, -17585113378152],
    ![17592186044416, -9448458257956, 17574410717479, -8787340681202, -8820355706217, -8110442116520],
    ![17592186044416, 9320876751871, -17584878888829, -8343396291047, -8873313264294, 7888525647883]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14890726503666, -776308580180, -14970047775624, 15277764832824, 15359318026646],
    ![0, -14970047775624, -485653815340, 15229524851676, -15251168294070, 15477345033358],
    ![0, 101248899840, -35664194208, -506973042504, -57407512033, 498795848906],
    ![0, 14839529856738, 790631238128, -15240329838092, 15221246172280, -15611077429054],
    ![0, 14919995522713, 506995351600, 15487825804544, -15190435199001, -15724381479856]]
  yr := Matrix.of ![
    ![4514261974021, 8721072088024, 4356851982371],
    ![-4385400983230, -72410139362, 4457811122592],
    ![-4226050861018, -61636138543, 4287686999562]]
  yi := Matrix.of ![
    ![-2637838933033, -4946726955958, 7584565888992],
    ![-7586829976793, 125397949699, 7461432027094],
    ![2544854486069, -10030343796538, 7485489310469]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2773
