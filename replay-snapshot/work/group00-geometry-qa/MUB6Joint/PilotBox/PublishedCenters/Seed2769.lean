import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2769
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2769

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2769 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9268252333162, -17545665744272, 9620093463295, -8553921231949, 8155559801672],
    ![17592186044416, -8316926935690, -17571572523378, 8299944344705, -9060016254086, 9056385324033],
    ![17592186044416, -8794567880562, 17570535663052, -8049791833981, -8777066068547, -9541295924378],
    ![17592186044416, 17583581622201, -17592184712578, -17589637076407, 17589882807943, -17583828685576],
    ![17592186044416, -8796020517204, 17546701272760, -9872794942028, -8791065297777, -7679006560167]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14952742507988, -1278523919065, -14728842845886, 15372554809756, 15587554463183],
    ![0, 15502055869069, -851380571191, 15511155137389, -15079824776736, -15082005658532],
    ![0, 15236160461728, 872517240385, -15642437829537, -15246249409271, 14780009536695],
    ![0, -550151939689, -6845428816, 299461753233, -284662298463, 542197913734],
    ![0, -15235321883120, 1264232678688, 14560663784801, 15238181674713, -15827756255081]]
  yr := Matrix.of ![
    ![8822856715288, 8877700463051, -108371133923],
    ![228060114123, -8922947537487, 8694887423364],
    ![-147121800357, -8851200341464, 8998322141821]]
  yi := Matrix.of ![
    ![267540882055, -265801394596, -1739487459],
    ![-5278265655139, -163659620513, 5441925275652],
    ![4871079567053, 46120644595, -4917200211648]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2769
