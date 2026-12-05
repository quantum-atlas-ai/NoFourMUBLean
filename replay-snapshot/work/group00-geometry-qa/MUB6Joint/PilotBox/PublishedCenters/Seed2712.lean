import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2712
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2712

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2712 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17513484656483, -9496949098483, 9936509955848, -8585871692892, 8067609447593],
    ![17592186044416, -17573531005117, -8067745520164, 8315761508853, -9052178718463, 8785507690474],
    ![17592186044416, 17570723286373, -8804161202210, -8082725831266, -8748387341862, -9527634955451],
    ![17592186044416, -17592161831708, 17573057839789, -17589849688479, 17590512361837, -17573744725855],
    ![17592186044416, 17516268162519, -8796388063349, -10171881989373, -8796260653037, -7343923501177]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -1662186815157, -14808543738065, -14517257995871, 15354732726249, 15633255822843],
    ![0, -809949278381, 15633185601253, 15502681069713, -15084530826988, -15241386565597],
    ![0, 868730691911, 15230619007343, -15625445688298, -15262723503297, 14788819492340],
    ![0, -29187468643, -820151193856, 286701513901, -242661635597, 805298784195],
    ![0, 1632592870269, -15235109676675, 14353321100554, 15235183239633, -15985987533781]]
  yr := Matrix.of ![
    ![8849607500787, 8961308357303, -218729813673],
    ![271041151446, -9051282457688, 8780241306242],
    ![-128016166828, -8894290225944, 9022306392772]]
  yi := Matrix.of ![
    ![308941119806, -308020891274, -920228532],
    ![-5246133947539, -249405130498, 5495539078037],
    ![4903212336056, 169730132721, -5072942468777]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2712
