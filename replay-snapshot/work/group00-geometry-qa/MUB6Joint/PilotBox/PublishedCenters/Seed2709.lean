import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2709
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2709

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2709 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, -17542495824170, -8102442734718, 6932607406304, -9379869934987, 10500015043154],
    ![17592186044416, -17540789439188, -9448984827951, 10575956445460, -8165967939909, 6987599717172],
    ![17592186044416, 17541300583998, -8809086155023, -9918006498241, -8810564767593, -7595829207557],
    ![17592186044416, -17592186044235, 17574999528210, -17574967443177, 17578209650488, -17578241735702],
    ![17592186044416, 17541984679178, -8806671854935, -7607775954762, -8813993052415, -9905729861482]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, -1321306202334, -15615230755643, 16168610465077, 14882978526628, -14115052033729],
    ![0, -1343769203177, 14839194571893, -14058241536020, -15582104396574, 16144920563878],
    ![0, 1337080268034, 15227771042892, 14529905606101, -15226915587124, -15867841329902],
    ![0, -79911915, 777432572495, -778157562840, 701110051860, -700305149601],
    ![0, 1328075049392, -15229167431637, -15862116972318, 15224931405209, 14538277949354]]
  yr := Matrix.of ![
    ![-15087191555, 8807419444034, 8799853791937],
    ![8128868428895, -8760791022848, 631922593953],
    ![9343948776333, -8782409418501, -561539357832]]
  yi := Matrix.of ![
    ![-638814996, -333202252865, 333841067860],
    ![6093906382169, -697472362926, -5396434019243],
    ![-3986627992726, -707976293941, 4694604286667]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2709
