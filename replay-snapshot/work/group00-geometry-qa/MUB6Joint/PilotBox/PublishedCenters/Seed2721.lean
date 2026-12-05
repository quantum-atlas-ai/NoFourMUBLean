import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2721
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2721

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2721 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9606378879904, -17532721277011, -8382881952809, 7929085197910, -9212046892410],
    ![17592186044416, -8631529006571, 17590932724680, -8778681116021, -8995917880686, -8776990765817],
    ![17592186044416, -17584972486925, -17592186017311, 17586029410638, -17586355697828, 17585298747009],
    ![17592186044416, -10011991003820, 17532707570218, -8803529419845, -7506774481607, -8802598709362],
    ![17592186044416, 9029927572997, -17590919044993, -9213122966380, 8567776817796, -8385848423836]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14737791375816, -1445231622958, 15466489581887, 15703968216525, -14987434799638],
    ![0, -15329113373906, 209989754788, -15245319533698, 15118150392997, 15246292759819],
    ![0, 503738479203, 976569649, -465380907971, 452883087377, -492217228258],
    ![0, 14465304903830, 1445397896273, 15230984195884, -15910164886123, -15231522109864],
    ![0, 15097861366689, -211132597752, -14986773336102, -15364836810776, 15464881377941]]
  yr := Matrix.of ![
    ![8835371177356, 4071913268004, 4684901599057],
    ![37614835080, 4289352073839, -4326966908919],
    ![38725428213, 4073737715732, -4112463143945]]
  yi := Matrix.of ![
    ![-5126633619667, 7854413564721, -2727779945054],
    ![-63369109019, 7750030468410, -7686661359391],
    ![-10212110840030, 7856866794815, 2355244045214]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2721
