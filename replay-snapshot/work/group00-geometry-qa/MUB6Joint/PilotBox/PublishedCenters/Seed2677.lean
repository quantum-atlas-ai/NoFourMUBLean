import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2677
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2677

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2677 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 10237768957660, -17530481438238, -8933213200098, 6611637621240, -7977897984979],
    ![17592186044416, -8417790873011, 17588469223185, -8858128148350, -9128153103352, -8776583142887],
    ![17592186044416, -17590965678673, -17592105796643, 17591630518545, -17568623138641, 17567878050996],
    ![17592186044416, -10071843680991, 17528726991425, -8780466025255, -7466220946206, -8802382383389],
    ![17592186044416, 8250645230600, -17586795024145, -8612009189258, 9959173522543, -9603200584156]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14306400546291, -1472151610714, 15155286593890, 16302492379595, -15679226816479],
    ![0, -15447517814833, 361607807456, -15199295231317, 15038677825630, 15246527413065],
    ![0, -207210793862, 53136250163, 139805294403, -910214718488, 924483967785],
    ![0, 14423694904116, 1492896473783, 15244291593928, -15929235844942, -15231647126885],
    ![0, 15537434250871, -435488920687, -15340088250903, -14501719641795, 14739862562514]]
  yr := Matrix.of ![
    ![8860891075514, 3843684298959, 4887610669943],
    ![68591790135, 3638012827330, -3706604617465],
    ![38908967167, 3960712710513, -3999621677680]]
  yi := Matrix.of ![
    ![-5193375261531, 7906743171523, -2713367909992],
    ![-97582830751, 8113464333623, -8015881502872],
    ![-10266190938188, 8092285839376, 2173905098812]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2677
