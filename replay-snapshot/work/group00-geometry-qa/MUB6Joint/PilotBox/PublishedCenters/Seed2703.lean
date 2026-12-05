import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2703
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2703

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2703 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9568508897628, -17540448796511, -8447106370834, 8220450903140, -9393590677840],
    ![17592186044416, -8805560289017, 17592157931274, -8759362433734, -8828976405595, -8790444847343],
    ![17592186044416, -17586686449763, -17592169897565, 17588099170466, -17579671053207, 17578242185654],
    ![17592186044416, -9920487669436, 17540459172408, -8815189158964, -7599037673207, -8797930715217],
    ![17592186044416, 9152039466173, -17592184454023, -9158627251349, 8195048184453, -8188461989671]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14762406555076, -1348208380901, 15431506853874, 15553430385944, -14874322303841],
    ![0, -15229810170118, 31450635131, -15256427484042, 15216247416850, 15238539602179],
    ![0, 439851723944, -23835195366, -379179892935, 663457219703, -700293855346],
    ![0, 14528211666338, 1348073381688, 15224238894376, -15866305060175, -15234218882227],
    ![0, 15024153334912, -7480440553, -15020138371273, -15566829962322, 15570295439235]]
  yr := Matrix.of ![
    ![8802887497930, 4182987996942, 4606310549544],
    ![6427750345, 4409726548304, -4416154298650],
    ![17089007977, 4137709714851, -4154798722828]]
  yi := Matrix.of ![
    ![-5073110135009, 7788530651989, -2715420516979],
    ![-11142441332, 7629334396269, -7618191954937],
    ![-10159580593622, 7723099064689, 2436481528933]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2703
