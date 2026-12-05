import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2708
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2708

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2708 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 9362084811488, -17527283213917, -8089061343215, 8197639181676, -9535565480448],
    ![17592186044416, -8610537906591, 17590359400203, -8762276450869, -9045781725793, -8763949361365],
    ![17592186044416, -17571092329551, -17592185974630, 17574381005649, -17573483237697, 17570194491813],
    ![17592186044416, -10059232235977, 17527310130157, -8810109325173, -7444122205703, -8806032407719],
    ![17592186044416, 9286591616214, -17590386386228, -9505119930807, 8273561943101, -8056833286696]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -14894172612262, -1509752615661, 15622166828166, 15565465674640, -14783707274883],
    ![0, -15340914144226, 253507382630, -15254754053077, 15088367797434, 15253793017239],
    ![0, 861234095790, -1566960433, -791291406264, 810985028058, -879360757151],
    ![0, 14432493084843, 1509440102372, 15227179105134, -15939575101235, -15229537191115],
    ![0, 14941359575855, -251627908909, -14803300473959, -15525243398897, 15638812205910]]
  yr := Matrix.of ![
    ![8846813390993, 4062762620580, 4682610032843],
    ![46921156131, 4439039060292, -4485960216422],
    ![51243568701, 4059331740765, -4110575309465]]
  yi := Matrix.of ![
    ![-5133313113782, 7874730603752, -2741417489970],
    ![-82670764386, 7684309132817, -7601638368432],
    ![-10224371832062, 7869139581533, 2355232250529]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2708
