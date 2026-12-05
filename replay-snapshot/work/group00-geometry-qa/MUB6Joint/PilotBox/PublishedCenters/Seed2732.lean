import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2732
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2732

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2732 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8797657386318, 17592186021466, -8753106868997, -8838163972882, -8795443837685],
    ![17592186044416, 10606604991552, -17525094985276, 7173160701206, -8504616053268, -9342240698629],
    ![17592186044416, 8269435141841, -17592154080604, 9033740858781, -9063403929987, -8239804034447],
    ![17592186044416, -10091076558561, 17525031409342, -7456249313317, -8774526853600, -8795364728280],
    ![17592186044416, -17579492232930, -17592154409345, -17589731422090, 17588524765322, 17580667254625]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -15234376729434, -898597687, 15260017364383, 15210912773722, -15235654810984],
    ![0, -14035132360421, -1534944812816, 16063336371253, -15399886869969, 14906627671953],
    ![0, 15527441909607, 33535438699, -15095580012631, 15077788930186, -15543186265861],
    ![0, 14410245789389, 1535670512483, -15933905861370, -15247710920554, 15235700480052],
    ![0, -668178609142, -33362540678, -293867861635, 358896086615, 636512924840]]
  yr := Matrix.of ![
    ![4171227540514, 4639946636336, 8781011867565],
    ![4115996882044, -4115305166511, -691715533],
    ![3928780321257, -3913137844158, -15642477099]]
  yi := Matrix.of ![
    ![7794315207384, -2724122343562, -5070192863822],
    ![7717120122320, 2423793059878, -10140913182199],
    ![7855566047169, -7879189294037, 23623246868]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2732
