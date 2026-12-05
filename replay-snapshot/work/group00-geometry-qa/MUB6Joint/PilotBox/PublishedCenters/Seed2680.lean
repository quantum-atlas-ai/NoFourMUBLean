import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2680
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2680

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2680 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17565254441482, -7536108404388, 6645291536284, -9376203109234, 10240088374404],
    ![17592186044416, -17521201696058, -9999817295563, 11258349363813, -8122687681628, 6793171265020],
    ![17592186044416, 17525329896818, -8796697203050, -10090223566311, -8807784802176, -7422810369698],
    ![17592186044416, -17592167319181, 17534448862210, -17532354467261, 17576161051717, -17578274171902],
    ![17592186044416, 17561107515487, -8794012003625, -7873248910941, -8861671503095, -9624361142241]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -973060238288, -15896291389461, 16288803216294, 14885288881165, -14304740469709],
    ![0, -1578765640428, 14473723220952, -13517935471946, -15604709374034, 16227687265456],
    ![0, 1532260365939, 15234931182621, 14410843077461, -15228523785972, -15949510840049],
    ![0, -25667786951, 1424118295608, -1449674672356, 750714663132, -699490499433],
    ![0, 1045233299729, -15236481309720, -15732036149453, 15197229615709, 14726054543735]]
  yr := Matrix.of ![
    ![121723754538, 8704984919148, 8765477370730],
    ![7878815188398, -8558124828929, 679309640531],
    ![9388183747556, -8737254217230, -650929530327]]
  yi := Matrix.of ![
    ![9285963815, -316290762158, 307004798343],
    ![6214365258485, -691687432803, -5522677825682],
    ![-3555762917092, -988711719073, 4544474636165]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2680
