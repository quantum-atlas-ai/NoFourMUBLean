import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2734
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2734

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2734 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9794737858887, -7791777621041, -8771242713525, 17553318726570, -8787746577534],
    ![17592186044416, -17539217024219, -17565824142224, 17565369486243, -17592185880173, 17539671515957],
    ![17592186044416, -7885608093501, -9715633259951, -8765281436313, 17560968991111, -8786632245762],
    ![17592186044416, 8596423285387, 8614917075612, -9644933634014, -17555130793340, -7603461978061],
    ![17592186044416, 9030953646804, 8866131903187, -7976097746807, -17559157088584, -9954016759016]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 14613285739252, -15772546126913, -15249600358101, 1168764948478, 15240095797284],
    ![0, 1364139288595, 962721156835, -970981273311, 2403910920, -1358283083039],
    ![0, -15725844804558, 14665997415092, 15253027606465, 1047558072175, -15240738289174],
    ![0, -15348827854915, 15338455385132, -14712588657909, -1141224189227, 15864185316918],
    ![0, 15097247631625, -15194627830145, 15680142682856, -1077502742346, -14505259741989]]
  yr := Matrix.of ![
    ![4468268730820, 8824172350342, 4299744963254],
    ![60997951820, -113060534364, 52062582544],
    ![3847330939203, -8881035787029, 5033704847826]]
  yi := Matrix.of ![
    ![2421237972654, 290900773298, -2712138745952],
    ![-10246373980699, -3788459889, 10250162440588],
    ![-7807076462611, 295845605792, 7511230856819]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2734
