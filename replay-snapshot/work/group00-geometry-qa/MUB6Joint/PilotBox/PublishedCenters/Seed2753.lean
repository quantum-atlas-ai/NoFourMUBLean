import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2753
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2753

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2753 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 17592109122915, -17527243664694, -17592186009587, 17527240199943, -17592105692993],
    ![17592186044416, -8799557197799, 9999643264383, 8848354514700, -10048550553544, -17592076072156],
    ![17592186044416, -8820648014565, 8008364001547, 8268077888771, -7465132778981, -17582847141188],
    ![17592186044416, -8747485845240, -8768971470103, -8847361168219, -8820553308223, 17592185747368],
    ![17592186044416, -8816604109728, -9303978175550, -8269071270081, -8785189603610, 17582657114552]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -52023348515, 1510211687077, -1106995770, -1510251897818, 53170555026],
    ![0, 15233279454668, 14473843456609, -15204987083307, -14439932188006, -62203639963],
    ![0, -15221076782689, -15663687810987, 15528164664460, 15929745836438, -573145907222],
    ![0, 15263240193638, -15250906503479, 15205565105593, -15221131664832, 3232869080],
    ![0, -15223419517102, 14930539170781, -15527635690976, 15241569914217, 578946123079]]
  yr := Matrix.of ![
    ![4742408540284, 8784319925832, 4065457578299],
    ![-4060778047398, 8791601874117, -4730823826718],
    ![8813954316293, -8358905505, -8805595410788]]
  yi := Matrix.of ![
    ![-7428082351780, -371767164099, 7799849515879],
    ![-2345147324914, -385108739644, 2730256064558],
    ![-5039538986362, -13261525787, 5052800512149]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2753
