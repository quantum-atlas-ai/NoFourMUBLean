import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2666
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2666

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2666 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -8810669888290, -8704291208364, -8884905217302, 17592185828953, -8784505559413],
    ![17592186044416, -17508864907373, -17581212016537, 17576032848356, -17592001906826, 17513859937964],
    ![17592186044416, 11117790171533, 7214074070515, -8183501414110, -17552552541919, -10187996330435],
    ![17592186044416, -9795274744503, -7802484420146, -8746214307345, 17552195914231, -8800408486652],
    ![17592186044416, 7404833324217, 9281727530115, -9353597954014, -17592013338854, -7333135605880]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15226854761930, -15287914324111, -15183657961799, 2753349438, 15241964174541],
    ![0, 1710163581859, 621284034011, -753710245962, 80490568197, -1658227938105],
    ![0, 13633772461176, -16045003743423, 15572903211239, 1180215694065, -14341887623056],
    ![0, -14612925870648, 15767252350829, 15263968851886, -1185507659110, -15232787672957],
    ![0, -15957864934317, 14944381682694, -14899503855364, -77951952591, 15990939059577]]
  yr := Matrix.of ![
    ![4131358668522, 8861159224505, 4599668151389],
    ![106842815196, -268181334432, 161338519235],
    ![4200123571458, -8997824356869, 4797700785412]]
  yi := Matrix.of ![
    ![2443848735934, 289975705068, -2733824441002],
    ![-10400748107764, -7890253449, 10408638361214],
    ![-7976216527061, 323299086089, 7652917440973]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2666
