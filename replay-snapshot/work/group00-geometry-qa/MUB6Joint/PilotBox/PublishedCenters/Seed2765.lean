import MUB6Joint.PilotBox.Core
import QatlibOpenQuestions.OpenQuestions.MUB6.CenterAtlasBatch.Record2765
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2765

open Matrix Metric
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open Center Trig Trig.Record2765 PublishedFlat.Physical

/-- Original physical center and its computed side adjoint inverse on the dyadic grid. -/
def tables : Tables where
  re := Matrix.of ![
    ![17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416, 17592186044416],
    ![17592186044416, 17584608589889, -17564601679271, -17584255264361, 17564238785100, -17592176475774],
    ![17592186044416, -9250675262829, 9670738582011, 9211317295931, -9631451778671, -17592114880858],
    ![17592186044416, -8336926879859, 8054921584303, 8211964933378, -7930440637853, -17591705044385],
    ![17592186044416, -8784720709057, -8841874338520, -8752292409010, -8805369493935, 17592070906106],
    ![17592186044416, -8804471782561, -8911370192939, -8678920600354, -8789162919057, 17591739450495]]
  im := Matrix.of ![
    ![0, 0, 0, 0, 0, 0],
    ![0, 516285349143, 984772902709, -528182372994, -991224354685, 18348475826],
    ![0, 14963623124198, 14695639662831, -14987883222624, -14721417949929, 50038385525],
    ![0, -15491309177123, -15639796932571, 15557912512748, 15703283768398, -130090171451],
    ![0, 15241840173851, -15208756293766, 15260484507660, -15229920482282, -63647905463],
    ![0, -15230439470069, 15168140660798, -15302331424789, 15239279018497, 125351215563]]
  yr := Matrix.of ![
    ![4703109828392, 8679645309223, 4209430906801],
    ![-4093789200566, 8760149474935, -4666360274369],
    ![8780577992179, -81073676286, -8699504315892]]
  yi := Matrix.of ![
    ![-7296665140956, -311537464228, 7608202605183],
    ![-2475300491817, -187363227651, 2662663719468],
    ![-4842090863566, -133081023825, 4975171887391]]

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

end MUB6Joint.PilotBox.PublishedCenters.Seed2765
