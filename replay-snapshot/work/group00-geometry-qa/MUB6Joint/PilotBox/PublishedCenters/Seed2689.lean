import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2689
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2689

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2689 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -9154342071749, -8393935660824, -8848311912441, 17587636680335, -8783233079737],
    ![17592186044416, -17521143546365, -17587068729818, 17584553670494, -17592057869602, 17523530430876],
    ![17592186044416, 10489812297744, 7993228786717, -8395508928079, -17585165562616, -10094552638182],
    ![17592186044416, -9237570367228, -8386737688828, -8744072712830, 17584215906094, -8808021181624],
    ![17592186044416, 7831057643182, 8782327248337, -9188846161560, -17586815198627, -7429909575749]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 15022750449061, -15460493327941, -15205011875086, 400057273259, 15242697480707],
    ![0, 1579410855040, 424291543638, -518152516997, 67154552369, -1552704434051],
    ![0, 14122636006760, -15671416763795, 15459639053351, 496952670528, -14407810966844],
    ![0, -14971716786389, 15464399139965, 15265195780405, -529491066223, -15228387067757],
    ![0, -15753080524472, 15243219408132, -15001670441672, -434673429933, 15946204987944]]
  yr := Matrix.of ![
    ![4273975278350, 8870775315567, 4447435450499],
    ![134372759369, -307326879635, 172954120267],
    ![4140821445428, -9027832423653, 4887010978225]]
  yi := Matrix.of ![
    ![2478630427538, 247060218128, -2725690645666],
    ![-10427088002321, -7902019905, 10434990022226],
    ![-7964681599560, 280612984659, 7684068614901]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2689
