import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2657
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2657

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2657 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9081957747971, -17523022415673, -7765898927145, 8417485066751, -9802707516320],
    ![17592186044416, -8514103386695, 17588177444498, -8753152840117, -9165851008108, -8747256253994],
    ![17592186044416, -17548251443503, -17592185743317, 17554364801817, -17557160009645, 17551046350232],
    ![17592186044416, -10099554841111, 17522929888643, -8811282580468, -7396637599384, -8807640912097],
    ![17592186044416, 9487765878921, -17588085218568, -9816216498502, 8109977505969, -7785627712236]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -15066620499814, -1558427169028, 15785304041250, 15447684453418, -14607940825826],
    ![0, -15394643657520, 375531626088, -15259990995374, 15015731254871, 15263371771935],
    ![0, 1242530119132, 3254840041, -1152946757698, 1109568482374, -1202406683850],
    ![0, 14404304975692, 1559467197164, 15226500225215, -15961665390702, -15228607007369],
    ![0, 14814429062510, -379826494265, -14598866513394, -15611318799961, 15775582745110]]
  yr := Matrix.of ![
    ![8871949135320, 4027450262077, 4692786647020],
    ![67913280897, 4562171396110, -4630084677007],
    ![73960915843, 4033581298715, -4107542214557]]
  yi := Matrix.of ![
    ![-5162661109194, 7915646199933, -2752985090739],
    ![-124667278308, 7652879719284, -7528212440976],
    ![-10258901192771, 7923908470232, 2334992722539]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2657
