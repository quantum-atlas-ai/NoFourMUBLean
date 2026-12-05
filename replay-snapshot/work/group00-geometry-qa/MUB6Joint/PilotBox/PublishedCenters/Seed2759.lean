import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2759
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2759

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2759 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 8934287830872, 8530227075431, -9727630579625, -17540529033928, -7788541337167],
    ![17592186044416, -17551217655107, -17561689033857, 17557318455191, -17592185048668, 17555587238025],
    ![17592186044416, -9931692077225, -7592203676045, -8803662116620, 17540328672555, -8804956847081],
    ![17592186044416, 9430898751732, 8217108136606, -7863508268386, -17587277476460, -9789407187909],
    ![17592186044416, -8474462894688, -9185628546552, -8754703534976, 17587476842085, -8764867910285]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15154653106438, -15385715318532, 14658042609015, 1347164069915, -15774144466835],
    ![0, -1199903597962, -1035416872308, 1107058482806, -5919016359, 1134181003823],
    ![0, -14520554476484, 15869576338479, 15230907496198, -1349770306417, -15230159051776],
    ![0, -14850695557984, 15555196678045, -15736907178171, 415548778562, 14616857279547],
    ![0, 15416500525992, -15003640825683, -15259101409848, -407023525701, 15253265235241]]
  yr := Matrix.of ![
    ![3771062964633, 8790223535355, 5030899544428],
    ![-640751959230, -7837752478, 648589711708],
    ![5186175680826, -8794072737123, 3607897056296]]
  yi := Matrix.of ![
    ![7716610544596, -279259500546, -7437351044051],
    ![10126461789249, -249902773, -10126211886476],
    ![-2329304375959, -281368981147, 2610673357106]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2759
