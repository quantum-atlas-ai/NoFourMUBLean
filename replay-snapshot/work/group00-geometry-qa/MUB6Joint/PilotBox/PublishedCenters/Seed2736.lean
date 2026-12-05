import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2736
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2736

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2736 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9776802986662, -17527668365752, -9350990867768, -8531664246464, 8041334448906],
    ![17592186044416, -8876866524808, 17592128734398, -8795863838692, -8753919882506, -8757664532808],
    ![17592186044416, -17588819979605, -17592155211621, 17580299848920, 17589998453421, -17581509155531],
    ![17592186044416, -10047549925075, 17527529694388, -8795157598317, -8819616574706, -7457391640706],
    ![17592186044416, 9144247398410, -17592020895831, -8230473588559, -9076983794160, 8163044835723]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14625290875102, -1505274553553, -14901140211818, 15384918427049, 15646787213425],
    ![0, -15188359046391, -44904495308, 15235412339432, -15259550993132, 15257402195398],
    ![0, 344124318226, -32936781753, -646581041650, -277424277968, 612817783146],
    ![0, 14440628460163, 1506888394566, -15235820051514, 15221674457710, -15933371260925],
    ![0, 15028897143104, 76227436048, 15548128965550, -15069617613659, -15583635931044]]
  yr := Matrix.of ![
    ![4637942561219, 8789328222655, 4164915260542],
    ![-4350079265341, -6443874895, 4356523140236],
    ![-4118053335757, 7250072729, 4110803263028]]
  yi := Matrix.of ![
    ![-2734807433602, -5051309612327, 7786117045930],
    ![-7651029411609, 10957545831, 7640071865778],
    ![2427568789337, -10138006106640, 7710437317303]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2736
