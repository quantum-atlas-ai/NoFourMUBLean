import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2718
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2718

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2718 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9111579016242, -17548414881223, -8028064005197, 8068150852101, -9195437026339],
    ![17592186044416, -9045801309044, 17589794126878, -8795634541350, -8596043064995, -8744501255905],
    ![17592186044416, -17568318573289, -17592132781629, 17570528010574, -17587274976238, 17585012276166],
    ![17592186044416, -9843561446880, 17548920200543, -8797486880205, -7672343301389, -8827714616485],
    ![17592186044416, 9753916268555, -17590352708985, -9541528628238, 8195324446105, -8409545421853]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -15048725449423, -1240219729650, 15653600165770, 15632976416828, -14997631403524],
    ![0, -15088356056862, -290090322826, -15235544717415, 15349040798893, 15264950298210],
    ![0, 916074412240, 43289893606, -872671330447, 415654582016, -502347557416],
    ![0, 14580442649757, 1233048910764, 15234475193257, -15830987274550, -15216979479228],
    ![0, 14640564444289, 253971248106, -14779859311166, -15566684523187, 15452008141958]]
  yr := Matrix.of ![
    ![8769620415449, 3995707519986, 4826858108981],
    ![-25122413210, 4324423303445, -4299300890235],
    ![-43799963501, 4067056863163, -4023256899662]]
  yi := Matrix.of ![
    ![-5017665091449, 7716065863986, -2698400772537],
    ![42114014661, 7625327916454, -7667441931114],
    ![-10105450775115, 7821707311758, 2283743463357]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2718
