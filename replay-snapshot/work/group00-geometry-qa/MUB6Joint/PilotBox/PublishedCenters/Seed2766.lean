import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2766
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2766

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2766 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8481069870901, -17565909465982, -9484940769530, 9277295484177, 8662438577820],
    ![17592186044416, -9146022855993, -17547096760217, -8086867786777, 8002141619465, 9185659739106],
    ![17592186044416, -8785036857529, 17545177994453, -8795990200930, -7671519834665, -9884817145746],
    ![17592186044416, 17587751719208, -17592183629061, 17573610452696, -17588135188143, -17573229399115],
    ![17592186044416, -8767808179201, 17567825816391, -8797997739874, -9611968125251, -7982237816481]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15412866821790, -961163073714, -14816237998219, -14947133448277, 15311667698420],
    ![0, -15027816732280, -1258731547606, 15623302442843, 15666867565770, -15003621728727],
    ![0, -15241657955525, 1285199970546, 15235339385996, -15831386333726, 14552504932709],
    ![0, -394967447837, 9218607699, -808223656075, 377505529693, 816466966519],
    ![0, 15251575313851, 925476043075, -15234180174545, 14734146686541, -15677017868922]]
  yr := Matrix.of ![
    ![8862156650198, -87640033394, 8817669427612],
    ![-8937160091349, 9054084156413, -116924065065],
    ![-8812744243871, 8623503661887, 189240581984]]
  yi := Matrix.of ![
    ![-276756582442, -4939963411, 281696545853],
    ![97434516022, -4781005909332, 4683571393309],
    ![-64776151002, 5525070296952, -5460294145950]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2766
