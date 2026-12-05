import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2770
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2770

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2770 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8495194267146, -9056072922153, -8824050654351, 17589026425681, -8805894626447],
    ![17592186044416, -17542870275785, -17566796000153, 17564802132163, -17592183448623, 17544861547983],
    ![17592186044416, 7364942755260, 9883113288120, -9605774489939, -17589335295354, -7645132302503],
    ![17592186044416, 10517764826989, 7290861843275, -7934331675867, -17575946204010, -9890534834803],
    ![17592186044416, -9436829083734, -8143292253505, -8792831356422, 17576252477890, -8795485828645]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15405086308905, -15082193244021, -15219104437213, -333405485926, 15229616858255],
    ![0, 1316325304898, 944821734687, -981191051375, 9556742810, -1289512731020],
    ![0, -15976314594833, 14553662135543, -14738185311285, 316691788587, 15844145981989],
    ![0, 14101830833814, -16010257443390, 15701318119148, 755728029852, -14548619539423],
    ![0, -14846927852783, 15593966817181, 15237162680725, -748571075323, -15235630569801]]
  yr := Matrix.of ![
    ![4045911824877, 8818227994327, 4728046225211],
    ![42342376909, -89941795131, 47599418221],
    ![4278072715065, -8863675622390, 4585602907325]]
  yi := Matrix.of ![
    ![2408157690891, 285466088928, -2693623779819],
    ![-10240670011969, -2857934546, 10243527946514],
    ![-7832195758818, 285719226075, 7546476532744]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2770
