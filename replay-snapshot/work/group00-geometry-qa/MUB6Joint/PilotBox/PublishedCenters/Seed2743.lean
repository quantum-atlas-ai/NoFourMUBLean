import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2743
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2743

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2743 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9229732188246, -17504257830536, 10300425105243, -8879122555709, 7720501424832],
    ![17592186044416, -8329400210062, -17559296112196, 7772699935653, -8757548914288, 9281359256477],
    ![17592186044416, -8816721070722, 17555100638623, -7827122933616, -8758806496435, -9744636182265],
    ![17592186044416, 17584798131253, -17592169255075, -17592062307239, 17591967866642, -17584720479996],
    ![17592186044416, -8801130706638, 17508436514768, -10246125844456, -8788675944626, -7264690063465]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14976550121927, -1756692239258, -14261355211642, 15187040279858, 15807557292969],
    ![0, 15495357432533, -1075234795550, 15781956327770, -15257468559207, -14944610405546],
    ![0, 15223351778844, 1141687956130, -15755035906129, -15256746657769, 14646742828924],
    ![0, -509788686061, -24304776018, -65981812354, 87615069402, 512460205031],
    ![0, -15232370403389, 1714543854696, 14300416602355, 15239559867716, -16022149921379]]
  yr := Matrix.of ![
    ![8837957435725, 8924530257845, -170301649154],
    ![410095786489, -9011010276919, 8600914490430],
    ![-280283165588, -8848818650046, 9129101815633]]
  yi := Matrix.of ![
    ![355780537878, -354586975257, -1193562621],
    ![-5274247770265, -413714647188, 5687962417453],
    ![4862673032928, -82732427839, -4779940605089]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2743
