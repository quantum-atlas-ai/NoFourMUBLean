import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2662
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2662

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2662 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 17572737297808, -9516363471804, -8030920008812, -8783693687951, -8833946173657],
    ![17592186044416, -17566688193772, 10046743550526, 7887129249336, -9263542086370, -8695828564136],
    ![17592186044416, -17571447398721, 9071447686881, 8123078167166, -8320366566848, -8894897932894],
    ![17592186044416, 17565321459854, -9611077821961, -7979540255723, -8807901366980, -8758988059605],
    ![17592186044416, -17592109209585, -17582935988058, -17591933196383, 17583317663733, 17591474685877]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -826990739708, -14796075023257, 15652135114207, -15242432057175, 15213362705933],
    ![0, -946824019617, -14441189488796, 15725081940187, 14955661063136, -15292729494910],
    ![0, 853959094647, 15072950828737, -15604506109181, -15500209999049, 15177806184846],
    ![0, 971849696891, 14734727446463, -15678391088649, 15228456367304, -15256642422009],
    ![0, -51994032212, -570413763147, -94319856565, 558524625784, 158203026140]]
  yr := Matrix.of ![
    ![4336312463268, 8659990954227, 4595882626921],
    ![4261427262371, -117730008284, -4143697254087],
    ![4161498307529, -139148635948, -4022349671581]]
  yi := Matrix.of ![
    ![7517282078824, -4865829026824, -2651453052000],
    ![7415707028729, -9942773885198, 2527066856469],
    ![7537579310282, 218089245060, -7755668555343]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2662
