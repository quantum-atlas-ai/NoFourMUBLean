import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2688
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2688

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2688 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10354390555854, -17559438091009, -9408665502246, 6590015375732, -7568488382746],
    ![17592186044416, -8760245062787, 17592158990793, -8858485023517, -8765823297566, -8799791651338],
    ![17592186044416, -17575035980997, -17592128315030, 17579103113485, -17541587774733, 17537462912859],
    ![17592186044416, -9737175530746, 17559401172717, -8766000576618, -7853107667181, -8795303442589],
    ![17592186044416, 8125879974260, -17592179801888, -8138138055520, 9978317319332, -9966065480602]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14222222260891, -1072913672840, 14864791397399, 16311244807462, -15880900271130],
    ![0, -15255920695299, -30852293207, -15199087239353, 15252716208505, 15233144019354],
    ![0, -776608065883, 45068490901, 678338814162, -1333307227415, 1386507988235],
    ![0, 14651703740685, 1073517711512, 15252614323849, -15742099916752, -15235735859293],
    ![0, 15603047281389, -14820236366, -15596657296057, -14488553871800, 14496984122834]]
  yr := Matrix.of ![
    ![8790020956873, 3983992799950, 4818172287593],
    ![-6683342913, 3544447431491, -3537764088578],
    ![-25794360948, 4082710941710, -4056916580762]]
  yi := Matrix.of ![
    ![-5094481470784, 7751811195548, -2657329724764],
    ![9143686064, 8045674167452, -8054817853516],
    ![-10159953956307, 7906346926553, 2253607029754]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2688
