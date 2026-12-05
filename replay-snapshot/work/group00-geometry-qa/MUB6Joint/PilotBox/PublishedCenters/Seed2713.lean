import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2713
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2713

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2713 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17522152259438, -17556424441338, 17558964465648, -17592181719585, 17519607910297],
    ![17592186044416, -8463937971043, -9138429979903, -8785223645221, 17587959173669, -8792553621917],
    ![17592186044416, 7036650419635, 10066586388719, -9727012050419, -17587961029469, -7380449772881],
    ![17592186044416, 10138012712978, 7817583877474, -7819842603452, -17592185835230, -10135754196186],
    ![17592186044416, -8780758946547, -8781501889369, -8819072210972, 17592183366200, -8803036363728]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 1568180480181, 1121147027355, -1080637180303, -12335576302, -1596354750931],
    ![0, 15422281408523, -15032435176104, -15241550292696, -385618887901, 15237322948177],
    ![0, -16123602596604, 14427364565290, -14658453069555, 385534236108, 15969156864760],
    ![0, 14377263580141, -15759771322580, 15758650687117, 2712944990, -14378855889668],
    ![0, -15244122872241, 15243694906038, 15221989855436, 9707283105, -15231269172338]]
  yr := Matrix.of ![
    ![3967338171172, 8833121115737, 4791726757507],
    ![4283346934351, -8910323891059, 4626976956708],
    ![85124859972, -151192061447, 66067201475]]
  yi := Matrix.of ![
    ![2394102551661, 345745241304, -2739847792966],
    ![-7880431958768, 330230389453, 7550201569315],
    ![-10281872391608, -5954363013, 10287826754622]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2713
