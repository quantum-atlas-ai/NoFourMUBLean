import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2757
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2757

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2757 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 7719721771644, -17524133323765, -9037516397386, 10359015326711, -9109273421620],
    ![17592186044416, 9856477985334, -17525718317031, -8508823148404, 7107040677349, -8521163241664],
    ![17592186044416, -10118953577546, 17520023420161, -8815866840298, -7401324798681, -8776064248053],
    ![17592186044416, -17589536865373, -17592185931012, 17589518521478, -17588886454482, 17588904684973],
    ![17592186044416, -7459895358475, 17529828107230, -8819498179806, -10068030795314, -8774589818052]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -15807938056235, 1545885206689, 15093319952493, 14218854077678, -15050121180625],
    ![0, 14571714090867, 1527811275464, -15397562743841, -16092699668852, 15390737046362],
    ![0, -14390684080919, -1591788044415, -15223846480948, 15959492505897, 15246826100385],
    ![0, -305291144721, -1997510586, 306346215808, 340709719089, -339767279591],
    ![0, 15932199191008, -1479910927152, 15221743056488, -14426356633813, -15247674686531]]
  yr := Matrix.of ![
    ![-22475801956, 8813024655267, 8801637191104],
    ![-8899079271763, 8904250158326, -5170886563],
    ![-8722090216907, 8718858425043, 3231791864]]
  yi := Matrix.of ![
    ![-1814702566, -384918217883, 386732920449],
    ![4935650925951, -410141965526, -4525508960425],
    ![-5243995629352, -377304243908, 5621299873260]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2757
