import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2751
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2751

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2751 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8028597714664, -17568878646450, -9400577227505, 8809959726680, 8595907817523],
    ![17592186044416, -9556470257295, -17552644083864, -8209766933307, 8529141613585, 9197553616465],
    ![17592186044416, -8791565066452, 17553406490509, -8786410390163, -7771299700029, -9796317378281],
    ![17592186044416, 17569826084207, -17592185739491, 17578952234561, -17570419200195, -17578359423498],
    ![17592186044416, -8785379090213, 17568115934880, -8774383728002, -9589568484457, -8010970676625]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15653326437452, -905269533146, -14869907787578, -15227265658536, 15349116541808],
    ![0, -14770202640546, -1178853462709, 15559072489134, 15386317075791, -14996333461670],
    ![0, -15237893342050, 1167446101667, 15240866191820, -15782645874304, 14612226922866],
    ![0, -886691148064, -3275452374, -682237609917, 874859389144, 697344821211],
    ![0, 15241460693208, 919952346562, -15247793283460, 14748735067905, -15662354824215]]
  yr := Matrix.of ![
    ![8839875023455, -58195425172, 8810506446133],
    ![-8825901402167, 8874330500503, -48429098335],
    ![-8882226893527, 8780326244571, 101900648956]]
  yi := Matrix.of ![
    ![-259592736867, -1101723661, 260694460528],
    ![197355529406, -5059922732950, 4862567203544],
    ![65387056052, 5224698427930, -5290085483981]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2751
