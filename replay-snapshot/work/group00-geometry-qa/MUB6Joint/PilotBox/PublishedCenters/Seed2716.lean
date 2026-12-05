import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2716
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2716

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2716 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10250551478970, -17523339600613, -8972132856959, 7608717257117, -8955982322930],
    ![17592186044416, -8491224937264, 17588162257116, -8773116048520, -9097621989882, -8818385325866],
    ![17592186044416, -17591088988581, -17592159528688, 17590906874428, -17591142814258, 17591298412683],
    ![17592186044416, -10094264043193, 17524108619898, -8802950524610, -7430067939678, -8789012156833],
    ![17592186044416, 8333840445653, -17588957792129, -8634893488755, 8917929442285, -8620104651470]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14297244636584, -1554856605264, 15132278143704, 15861665471274, -15141842373130],
    ![0, -15407274544387, 376242260659, -15248522702890, 15057167195411, 15222387791207],
    ![0, -196463780807, -30544042412, 212144188079, 191583688574, -176720053434],
    ![0, 14408013161003, 1546165223821, 15231318783435, -15946131199545, -15239365968713],
    ![0, 15492969800776, -337006836804, -15327218412328, -15164285155713, 15335540604069]]
  yr := Matrix.of ![
    ![8845919379117, 4174360691235, 4571905974064],
    ![49557373292, 4144044101256, -4193601474548],
    ![64402733881, 4109851605739, -4174254339620]]
  yi := Matrix.of ![
    ![-5159153472581, 7893944710722, -2734791238140],
    ![-80449479112, 7846741183698, -7766291704585],
    ![-10236597033120, 7799974004473, 2436623028647]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2716
