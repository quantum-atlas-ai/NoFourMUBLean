import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2739
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2739

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2739 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9832685148795, -8802382435451, -17589229849617, -10086816357919, 9053557449776],
    ![17592186044416, -17523562490836, 17592139562142, -17592156708941, 17523577753832, -17592184160613],
    ![17592186044416, 7981662141599, -8830578195490, -17582138175667, -7416746269272, 8255614454413],
    ![17592186044416, -9333400899532, -8796628328386, 17581066218756, -8794801581406, -8248421453848],
    ![17592186044416, -8549569944442, -8754736647231, 17590272471053, -8817399589652, -9060752334144]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 14587779563251, 15231647096799, -322495145215, -14413228145803, -15083703369032],
    ![0, 1552342568870, -40440666026, 32127082067, -1552170263453, 8141278542],
    ![0, -15677310970913, -15215317892002, -594497260807, 15952331635174, 15534794488548],
    ![0, 14912164077355, -15234970950861, 625396220858, 15236025563284, -15538614910636],
    ![0, -15374975238563, 15259082412091, 259469103097, -15222958789202, 15079382512578]]
  yr := Matrix.of ![
    ![3979660047441, 8790886524353, 4821639472622],
    ![-8884141070030, -3620769853, 8887761839883],
    ![-4815212633535, 8793910123322, -3978697489787]]
  yi := Matrix.of ![
    ![7809358283308, -383817896088, -7425540387220],
    ![4926520128162, -5911276393, -4920608851769],
    ![2729602519798, -394034199648, -2335568320149]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2739
