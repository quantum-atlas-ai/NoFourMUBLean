import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2763
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2763

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2763 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9663920357945, -9248401118557, -17586092042913, -9293641616910, 8872028376019],
    ![17592186044416, -17582493440657, 17585310293996, -17592077425493, 17581468616069, -17584394088330],
    ![17592186044416, 8648925662907, -8335369505514, -17587913396857, -8289480750037, 7971651945086],
    ![17592186044416, -9132347440360, -8827441940725, 17588600357988, -8765639620468, -8455357400852],
    ![17592186044416, -9190191184251, -8766283773616, 17585296462860, -8824892673070, -8396114876339]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 14700124255823, 14965028786194, 463008077167, -14936975440757, -15191185678428],
    ![0, 583895736070, 491804519328, 61819711997, -613979741961, -523540225434],
    ![0, -15319304641492, -15492147205210, -387701129720, 15516749618271, 15682403358151],
    ![0, 15036131152989, -15217137661350, 355172167153, 15252821767313, -15426987426105],
    ![0, -15000846503390, 15252451561037, -492298826597, -15218616202866, 15459309971815]]
  yr := Matrix.of ![
    ![4411043040906, 8671556430959, 4509586572550],
    ![-8577332615653, -88342603917, 8665675219570],
    ![-4461453971396, 8755862429239, -4294408457843]]
  yi := Matrix.of ![
    ![7551160580120, -209134707981, -7342025872139],
    ![5172802843208, -141418195092, -5031384648116],
    ![2621590038627, -96209493016, -2525380545611]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2763
