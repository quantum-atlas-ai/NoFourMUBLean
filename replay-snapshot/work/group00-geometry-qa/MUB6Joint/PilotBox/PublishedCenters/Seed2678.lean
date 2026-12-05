import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2678
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2678

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2678 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10260160886675, -17499453235085, -8823761370225, 7961774062615, -9490906388396],
    ![17592186044416, -8048900350940, 17567938383768, -8733202202665, -9553171175614, -8824850698964],
    ![17592186044416, -17592178323434, -17592118034048, 17592154357892, -17573506610625, 17573462565800],
    ![17592186044416, -10273523226531, 17504101618903, -8797488877779, -7229077882946, -8796197676062],
    ![17592186044416, 8062254969815, -17572654777953, -8829887951639, 8801795562155, -8053693846794]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14290350184684, -1803925246351, 15219272160740, 15687420552698, -14812417282403],
    ![0, -15642896565597, 923336756277, -15271417390298, 14772336657102, 15218640542517],
    ![0, 16482045981, -48917251117, 33389660652, 810478394315, -811432849831],
    ![0, 14280746840949, 1758248087292, 15234474039713, -16038249367797, -15235219600156],
    ![0, 15636017863351, -828742346101, -15215718470807, -15231986236318, 15640429189874]]
  yr := Matrix.of ![
    ![8926949883400, 4246045772774, 4419190388242],
    ![124430982221, 4370035871124, -4494466853345],
    ![158502889714, 4108775294415, -4267278184129]]
  yi := Matrix.of ![
    ![-5284234506380, 8052496268610, -2768261762230],
    ![-219057767711, 7859446100641, -7640388332930],
    ![-10362923721109, 7849262069457, 2513661651652]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2678
