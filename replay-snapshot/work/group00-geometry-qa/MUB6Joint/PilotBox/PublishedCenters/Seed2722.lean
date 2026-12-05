import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2722
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2722

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2722 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9238391124448, -8301351746951, -8848887900878, 17584958827638, -8788514099777],
    ![17592186044416, -17524021258357, -17583841115769, 17580350009367, -17592066918033, 17527393238376],
    ![17592186044416, 10475873604360, 7866409440878, -8287212459332, -17584656166323, -10062600463999],
    ![17592186044416, -9257952961920, -8373923489840, -8740301350094, 17583628442485, -8803636685047],
    ![17592186044416, 7952305695949, 8800520867267, -9296134343479, -17584050230183, -7464828033970]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 14971210346965, -15510401961095, -15204676673282, 504215084686, 15239653202726],
    ![0, 1547155052991, 541794644427, -645215754234, 64740812543, -1508474755727],
    ![0, 14132978527077, -15735457169393, 15517961189384, 514662349061, -14430144896129],
    ![0, -14959121524214, 15471341739088, 15267355439986, -548653458912, -15230922195949],
    ![0, -15692222402818, 15232722746973, -14935424201855, -534964787379, 15929888645078]]
  yr := Matrix.of ![
    ![4301034705332, 8858417927125, 4432733411959],
    ![108991157114, -255383056432, 146391899318],
    ![4083196360854, -8988236436318, 4905040075464]]
  yi := Matrix.of ![
    ![2462670092363, 256799952040, -2719470044403],
    ![-10383716959979, -6896550152, 10390613510132],
    ![-7934985119959, 290305324863, 7644679795095]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2722
