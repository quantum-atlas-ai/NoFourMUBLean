import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2767
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2767

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2767 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17547882546710, -9066816977355, 7945505341239, -8315328701584, 9392336839994],
    ![17592186044416, -17571677535363, -8546943488773, 9260057124781, -9269225933346, 8535603788285],
    ![17592186044416, 17572675831447, -8776770043319, -9521852620507, -8795564227536, -8070674984500],
    ![17592186044416, -17592184677784, 17589472575490, -17589731043261, 17583563339779, -17583306238640],
    ![17592186044416, 17546882883994, -8791128110459, -7686164846668, -8795630521729, -9866145449555]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -1247729116517, -15075736788645, 15695666748937, 15502913223196, -14875114066972],
    ![0, -849210465410, 15376435439369, -14957819087926, -14952138991393, 15382733105361],
    ![0, 828295807201, 15246419823291, 14792543138172, -15235585310077, -15631673458587],
    ![0, 6934269045, -308973036762, 293890535879, -550735959710, 558884191548],
    ![0, 1261709505681, -15238145437252, -15824281335062, 15235547037983, 14565170228650]]
  yr := Matrix.of ![
    ![-115478198405, 8883144142976, 8824520099844],
    ![8627149163406, -8854454086451, 227304923045],
    ![9072200684720, -8930373149968, -141827534751]]
  yi := Matrix.of ![
    ![-5171169759, -261405467883, 266576637642],
    ![5560323344758, -158275477633, -5402047867125],
    ![-4792636197109, 49526439304, 4743109757805]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2767
