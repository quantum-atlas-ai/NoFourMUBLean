import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2758
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2758

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2758 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8275005427887, -9289244959350, -8800056628440, 17582665200871, -8810544229609],
    ![17592186044416, -17558591537144, -17504893673376, 17508689039664, -17592172906976, 17554783033416],
    ![17592186044416, 7871463541028, 10195712806047, -10244178427253, -17592088119542, -7823095844696],
    ![17592186044416, -8863249456752, -8773809811995, -8788364195453, 17592151488134, -8758914068351],
    ![17592186044416, 9233196836339, 7780049594258, -7268275832934, -17582741706903, -9754414935175]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -15524474064837, 14939710101154, 15232990945891, 578700488541, -15226927470749],
    ![0, 1086679830062, 1750344910341, -1711963181170, 21499590923, -1146561150156],
    ![0, -15732929528337, 14336402972781, -14301811709429, -58697662691, 15757035927675],
    ![0, 15196309383819, -15248123530595, -15239739649660, 34868895562, 15256684900875],
    ![0, 14974414379293, -15778334453681, 16020523594369, -576371312335, -14640232207645]]
  yr := Matrix.of ![
    ![4516777184022, 8836980485870, 4238428374523],
    ![84006402494, -166150341097, 82143938603],
    ![4949032355195, -8921043690404, 3972011335209]]
  yi := Matrix.of ![
    ![-2755138686946, 356479731837, 2398658955109],
    ![10307788605672, -6645129178, -10301143476494],
    ![7538265320602, 366206539100, -7904471859702]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2758
