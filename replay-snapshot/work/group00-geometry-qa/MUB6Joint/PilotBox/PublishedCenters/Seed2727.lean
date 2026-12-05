import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2727
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2727

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2727 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8790437851185, -8804650516060, -8793174332601, 17592184838418, -8796108182989],
    ![17592186044416, -17507433000709, -17571168995856, 17571412601227, -17592185863797, 17507189214718],
    ![17592186044416, 10219943963146, 8073038940158, -8043586182583, -17592148653486, -10249434111651],
    ![17592186044416, -8764233543227, -8825916059063, -8798102142360, 17592147609812, -8796081909577],
    ![17592186044416, 7249974387559, 9536510586404, -9528735988100, -17592183975363, -7257751054917]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15238543637953, -15230336145712, -15236964756074, -6514005642, 15235271269475],
    ![0, 1724760721673, 859668506124, -854674802937, -2520908106, -1727233516754],
    ![0, 14319139471752, -15630452715518, 15645629777823, -36270855984, -14298045678073],
    ![0, -15253629739217, 15218022721093, 15234119879860, 36773576704, -15235286438441],
    ![0, -16028814092162, 14783097634012, -14788110098672, 8532193029, 16025294363793]]
  yr := Matrix.of ![
    ![4075411372595, 8858974786562, 4657799885259],
    ![138556121757, -258143138175, 119587016418],
    ![4218947960135, -8991397061242, 4772449101108]]
  yi := Matrix.of ![
    ![2427091768291, 333523550656, -2760615318947],
    ![-10374954160990, -9743487355, 10384697648345],
    ![-7947205895991, 322396041921, 7624809854070]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2727
