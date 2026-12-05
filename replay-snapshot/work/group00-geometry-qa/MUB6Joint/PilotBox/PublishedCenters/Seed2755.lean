import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2755
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2755

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2755 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8263432288980, -9300021570669, -8812070802939, 17581761881851, -8798423263679],
    ![17592186044416, -17507851954871, -17557349661965, 17557904884690, -17592185753125, 17507296440856],
    ![17592186044416, 6728676021559, 10233481346269, -9716314066401, -17582479239010, -7255550106833],
    ![17592186044416, 10675415019982, 7365021190348, -7804301516777, -17584232598584, -10244088139386],
    ![17592186044416, -9224992842107, -8333317348399, -8817404542989, 17584949664452, -8801420975373]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15530637354172, -14933004004769, -15226044068810, -605523699991, 15233934419397],
    ![0, 1720502760143, 1106563449980, -1097718489202, -3201390694, -1726146330226],
    ![0, -16254535638346, 14309467822282, -14665546385471, 584323224875, 16026290976660],
    ![0, 13982865370605, -15976278436703, 15766353023340, 528936423632, -14301876380875],
    ![0, -14979469846574, 15493251169210, 15222955920143, -504534557822, -15232202684957]]
  yr := Matrix.of ![
    ![3885883542988, 8841020414505, 4865282086922],
    ![98089996681, -184940928785, 86850932104],
    ![4340457333301, -8935800744124, 4595343410822]]
  yi := Matrix.of ![
    ![2383756708650, 365040621940, -2748797330590],
    ![-10316668067641, -7553101851, 10324221169492],
    ![-7922632270636, 349500208682, 7573132061954]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2755
