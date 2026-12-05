import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2717
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2717

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2717 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9118119030891, -8431966828057, -8843048116298, 17588443555609, -8787495624779],
    ![17592186044416, -17508070618599, -17583184255398, 17580117422814, -17592089528369, 17511040935137],
    ![17592186044416, 10538784356234, 7939363260715, -8274017260835, -17587300401864, -10209015998666],
    ![17592186044416, -9168599444916, -8458024132252, -8747868740136, 17586583693571, -8804277420683],
    ![17592186044416, 7663818693755, 8941625910576, -9307369349960, -17587823363363, -7302437935424]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15044763712331, -15439784494347, -15208073837084, 362854120150, 15240240498950],
    ![0, 1718276181381, 562708860835, -651522234023, 58273897966, -1687736706159],
    ![0, 14086129138771, -15698774501080, 15525000746819, 414577370281, -14326932754792],
    ![0, -15014053218237, 15425525521019, 15263020747109, -443941224006, -15230551825886],
    ![0, -15835115814246, 15150324613574, -14928425422822, -391764164392, 16004980787887]]
  yr := Matrix.of ![
    ![4228925586300, 8870893053297, 4492367404819],
    ![139529860298, -307978043999, 168448183701],
    ![4126951592998, -9028415271237, 4901463678239]]
  yi := Matrix.of ![
    ![2460494602465, 284595507258, -2745090109723],
    ![-10426762510054, -9318088091, 10436080598145],
    ![-7980641946046, 311539938920, 7669102007126]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2717
