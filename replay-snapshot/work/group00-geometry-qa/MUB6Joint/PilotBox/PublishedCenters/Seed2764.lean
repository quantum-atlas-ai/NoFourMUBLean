import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2764
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2764

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2764 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9284833773591, 17584066437110, -8797661060478, -8764996140455, -8328761507001],
    ![17592186044416, 8927996786734, -17582966520265, -9521894702594, -8454006438284, 9038684829993],
    ![17592186044416, 9620093463295, -17583558937526, -8049791833980, -9134238011019, 7555309274814],
    ![17592186044416, -9268252333162, 17582428398912, -8794567880562, -8827515943776, -8284278285828],
    ![17592186044416, -17587190187692, -17592155422648, 17571729433199, 17588570489118, -17573140356393]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14942451994841, -534431807289, 15234374607653, -15253191550595, 15495700745072],
    ![0, -15158360175079, -569471833015, -14792516050153, 15427727796497, 15092620261751],
    ![0, 14728842845886, 550876494239, 15642437829537, -15034982732927, -15887174436735],
    ![0, 14952742507988, 585851020717, -15236160461728, 15217094732035, -15519527799012],
    ![0, 419226816045, -32823874652, -848135925308, -356648245010, 818381228924]]
  yr := Matrix.of ![
    ![4470436459592, 8717606225977, 4404143358847],
    ![-4266230022122, -66621977798, 4332851999920],
    ![-4565362806470, -73300711486, 4638663517956]]
  yi := Matrix.of ![
    ![-2613731518071, -4934720624931, 7548452143001],
    ![2576232217946, -10020808148361, 7444575930414],
    ![-7476025255068, 134195198120, 7341830056948]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2764
