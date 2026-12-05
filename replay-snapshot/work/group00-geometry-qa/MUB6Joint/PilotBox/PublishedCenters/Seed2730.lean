import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2730
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2730

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2730 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10325157258534, -17525902956366, -9090241352895, 7745697547805, -9046896541494],
    ![17592186044416, -8835841514889, 17592185968540, -8754930736805, -8756144796112, -8837454965150],
    ![17592186044416, -17589008638414, -17592066745442, 17588368017810, -17589673383804, 17590194705434],
    ![17592186044416, -10065482317740, 17525679399791, -8817056569780, -7461390816846, -8773935739841],
    ![17592186044416, 8572989168093, -17592081710939, -8518325402746, 8469325404541, -8524093503365]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14243459460675, -1525691772729, 15061624147729, 15795226472554, -15087699386880],
    ![0, -15212261979900, 1633904091, -15258971053616, 15258274415243, 15211324714182],
    ![0, -334342547597, -64787693626, 366497327981, 297321496777, -264688583535],
    ![0, 14428134859801, 1528257634393, 15223157467052, -15931498890551, -15248051070694],
    ![0, 15361929128371, 60587927872, -15392307889146, -15419323494024, 15389114326927]]
  yr := Matrix.of ![
    ![8781823686721, 4261006870553, 4549355487142],
    ![-14158044817, 4206784007930, -4192625963113],
    ![13470490267, 4152760438488, -4166230928755]]
  yi := Matrix.of ![
    ![-5055202609844, 7784007088462, -2728804478618],
    ![23069253081, 7711253091308, -7734322344389],
    ![-10134058575606, 7635286088829, 2498772486777]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2730
