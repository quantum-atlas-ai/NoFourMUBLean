import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2720
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2720

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2720 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10241085749375, -17556184085277, -9253210531969, 6783154047768, -7807031224314],
    ![17592186044416, -8778888179223, 17592132323238, -8850851103129, -8758301115880, -8796277969422],
    ![17592186044416, -17582495584496, -17592135588260, 17585099036905, -17559133625784, 17556479717219],
    ![17592186044416, -9777407047450, 17556187295229, -8768863286882, -7805073570824, -8797029434488],
    ![17592186044416, 8305519017378, -17592185989346, -8304360159341, 9747168220304, -9748327133410]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14304026443463, -1124904522715, 14962055496235, 16231877001308, -15765001531365],
    ![0, -15245200299046, -43475775186, -15203533950091, 15257036782578, 15235173241746],
    ![0, -583831176403, 42133901269, 499301195267, -1077885027820, 1120281107686],
    ![0, 14624887050839, 1124854424448, 15250968706194, -15765970835168, -15234739346313],
    ![0, 15508170868072, 1391972184, -15508791447605, -14645057920898, 14644286528246]]
  yr := Matrix.of ![
    ![8789304280328, 3993737209183, 4809144554905],
    ![-7334501516, 3652862064601, -3645527563085],
    ![-25123699175, 4081535398483, -4056411699308]]
  yi := Matrix.of ![
    ![-5089052644910, 7755628428092, -2666575783182],
    ![10314342579, 7996453118614, -8006767461193],
    ![-10156676510503, 7891334995660, 2265341514842]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2720
