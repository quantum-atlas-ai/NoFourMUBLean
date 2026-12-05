import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2685
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2685

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2685 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17551516455232, -7761349201569, 6698193466526, -9572805767642, 10595291913501],
    ![17592186044416, -17550986817299, -9768244719898, 10767054886088, -7947387479502, 6907378086195],
    ![17592186044416, 17552175592440, -8810291851006, -9791624368242, -8817859840047, -7724585577562],
    ![17592186044416, -17592186043854, 17553975686302, -17554014873335, 17567209029676, -17567169843204],
    ![17592186044416, 17550327679529, -8806275958245, -7711795155453, -8821341986901, -9803100623346]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -1195524965474, -15787541556324, 16267120645841, 14759620576300, -14043674700343],
    ![0, -1203275346855, 14631008335502, -13912423904601, -15694713825744, 16179404741699],
    ![0, 1185808497820, 15227073498261, 14615372114750, -15222692194964, -15805561915866],
    ![0, 140561264, 1158856085141, -1158262339918, 937110841373, -937845147861],
    ![0, 1212851253246, -15229396362581, -15811806516071, 15220674603035, 14607677022371]]
  yr := Matrix.of ![
    ![-29137175275, 8817969817403, 8803353402288],
    ![8048190715485, -8734254127102, 686063411617],
    ![9406763543186, -8798403042423, -608360500763]]
  yi := Matrix.of ![
    ![-1363067249, -299441595682, 300804662931],
    ![6215448352616, -822783359370, -5392664993247],
    ![-3859763815425, -826136630547, 4685900445972]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2685
