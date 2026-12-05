import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2747
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2747

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2747 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9342332671589, -17560694389963, -8079028745845, 8403592400280, 8986277362701],
    ![17592186044416, -8266337466440, -17573131047378, -9504711306217, 8955612680784, 8796381094836],
    ![17592186044416, -8776878850931, 17573787763081, -8788795349998, -9501266318059, -8099033288510],
    ![17592186044416, 17580948746874, -17592185732491, 17572991298991, -17581420704700, -17572519653090],
    ![17592186044416, -8787585802329, 17560037362335, -8792641941347, -7868704102721, -9703291560354]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14906570030517, -1052151302645, 15627357561186, 15455246506973, -15123882734997],
    ![0, 15529091239099, -818581097392, -14803562841654, -15142061000179, 15235113700125],
    ![0, 15246357186470, 804359048878, -15239491005844, 14805774149793, -15616999379297],
    ![0, -628689892673, 3312837949, -821575697629, 615350165110, 831602587243],
    ![0, -15240188502379, 1063060513209, 15237271983942, -15734309821697, 14674165826926]]
  yr := Matrix.of ![
    ![8841580595316, -60439464897, 8811044913997],
    ![-8823874159122, 8736610461570, 87263697552],
    ![-8882284189717, 8922400962127, -40116772410]]
  yi := Matrix.of ![
    ![-233096788330, -2327917367, 235424705698],
    ![64458777158, 5298103786526, -5362562563684],
    ![187584655853, -4975563868918, 4787979213064]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2747
