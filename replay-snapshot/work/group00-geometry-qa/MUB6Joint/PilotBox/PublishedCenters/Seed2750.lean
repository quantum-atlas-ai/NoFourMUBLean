import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2750
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2750

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2750 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17507251019600, -9260684590533, 9734320425547, 7712887108029, -8271457967860],
    ![17592186044416, -17557688697607, -8352464371652, 8361634681242, 9283171949460, -9326839605859],
    ![17592186044416, 17558332483213, -8771720309687, -7850829427672, -9745481639228, -8782487151041],
    ![17592186044416, -17592185635331, 17583994526509, -17581055503652, -17584756900752, 17581817468810],
    ![17592186044416, 17506606824909, -8791311299052, -10256256219881, -7258006561925, -8793218788466]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -1726606949496, -14957430619462, -14653600775035, 15811273898081, 15526364445912],
    ![0, -1101170931000, 15482937342172, 15477986796699, -14943484479134, -14916268728738],
    ![0, 1090857566455, 15249325645089, -15743236233981, 14646180302072, -15243127279635],
    ![0, 3793861822, -536792616424, 625697370012, 511208922864, -603907538274],
    ![0, 1733126452219, -15238039751375, 14293152842305, -16025178643884, 15236939100735]]
  yr := Matrix.of ![
    ![8838141752815, -172093989971, 8926138281572],
    ![319580719438, 8607748264611, -8927328984050],
    ![-184179946304, 9142640625295, -8958460678990]]
  yi := Matrix.of ![
    ![360222966853, -7960595760, -352262371092],
    ![-5451303540288, 5690721572533, -239418032245],
    ![4687346958664, -4769414143837, 82067185173]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2750
