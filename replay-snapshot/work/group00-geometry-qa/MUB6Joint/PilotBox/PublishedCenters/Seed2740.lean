import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2740
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2740

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2740 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10318156008471, -17530730452500, 6911326568912, -8238056951582, -9052881217717],
    ![17592186044416, -8851054594549, 17591833695900, -8699226474015, -8796184087634, -8837554584118],
    ![17592186044416, 8586383379305, -17592002291203, 9273293980197, -9341534323672, -8518326789042],
    ![17592186044416, -17588962691312, -17592155861208, -17581830187358, 17580666776392, 17590095919071],
    ![17592186044416, -10056708146330, 17530868864596, -7495749932152, -8797077457919, -8773519372610]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14248532078997, -1469183318419, 16177718469524, -15544112309291, 15084109237183],
    ![0, -15203415484215, -111341982825, 15290796858737, 15235227445555, -15211266837252],
    ![0, 15354446596506, 80406514916, -14949616335485, 14907070346014, -15392307121950],
    ![0, -336751043041, 32587977899, -603537144047, 636526133657, 271174075531],
    ![0, 14434252009747, 1467530808430, -15915361848729, -15234711615935, 15248290646488]]
  yr := Matrix.of ![
    ![3990613925500, 4822938264020, 8778633854897],
    ![3797600571819, -3779357645204, -18242926615],
    ![4042807666002, -4011391915664, -31415750338]]
  yi := Matrix.of ![
    ![7781140059806, -2713628241585, -5067511818221],
    ![7916476710752, -7943043807956, 26567097204],
    ![7856601495173, 2281023531566, -10137625026739]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2740
