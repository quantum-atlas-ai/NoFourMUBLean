import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2711
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2711

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2711 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9159795220823, -17540090717802, -8016202151415, 8401509101631, -9597197497653],
    ![17592186044416, -8437433427770, 17586506301738, -8766521091550, -9207889434729, -8766848392106],
    ![17592186044416, -17567279647659, -17592186031417, 17570112011800, -17569523140097, 17566690762957],
    ![17592186044416, -9935159223011, 17540116294602, -8803383390533, -7592982622692, -8800777102783],
    ![17592186044416, 9187891033200, -17586531891537, -9576191422718, 8376700051470, -7994053814831]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -15019426131977, -1352858984745, 15659677930564, 15456379092030, -14743771905872],
    ![0, -15436797821223, 446996555088, -15252315161075, 14989989392229, 15252127034980],
    ![0, 935786087893, -676285678, -881007215723, 892673765124, -946776351617],
    ![0, 14518182428761, 1352527335460, 15231068600089, -15869203657173, -15232574707136],
    ![0, 15002255436547, -445988620124, -14757424153856, -15469838592210, 15670995929644]]
  yr := Matrix.of ![
    ![8875203724041, 4093098942114, 4623883378261],
    ![72502831697, 4504227669936, -4576730501632],
    ![79173948411, 4090583782191, -4169757730602]]
  yi := Matrix.of ![
    ![-5182929542985, 7904347218021, -2721417675036],
    ![-131220309605, 7691672171144, -7560451861538],
    ![-10272599162928, 7899697666976, 2372901495951]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2711
