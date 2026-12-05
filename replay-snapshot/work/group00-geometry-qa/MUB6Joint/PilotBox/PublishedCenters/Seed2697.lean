import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2697
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2697

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2697 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -7961543798201, -17580157071711, 10368828139324, 7406334502940, -9825647816768],
    ![17592186044416, -9565233477850, -17541602587257, 6511539313780, 10707164854489, -7704054147578],
    ![17592186044416, -8838518838140, 17581080109499, -9314180822554, -8204178233375, -8816388259846],
    ![17592186044416, -8796118653788, 17540674529582, -7606654032525, -9935245428349, -8794842459335],
    ![17592186044416, 17569228723563, -17592181024529, -17551718642440, -17566261740121, 17548746639111]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -15687537415754, -650451501122, -14211699857459, 15957168265451, 14592520508884],
    ![0, 14764529059051, -1333112332882, 16342731276823, -13958568357828, -15815579645164],
    ![0, -15210706576921, 625005603750, 14924176540972, -15562020091761, 15223544523960],
    ![0, 15235265224138, 1345268325885, -15862655018969, 14518123435893, -15236001966947],
    ![0, 898449709486, 13289904369, -1192552941367, -954703251755, 1235516579268]]
  yr := Matrix.of ![
    ![8749782850322, 181948052158, 8660455141937],
    ![559806121052, 8107185596859, -8666991717911],
    ![-627737821836, 9185859006904, -8558121185068]]
  yi := Matrix.of ![
    ![242358990770, 2184569342, -244543560112],
    ![-5225651155730, 5830319374692, -604668218962],
    ![4869126278983, -3929466260669, -939660018314]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2697
