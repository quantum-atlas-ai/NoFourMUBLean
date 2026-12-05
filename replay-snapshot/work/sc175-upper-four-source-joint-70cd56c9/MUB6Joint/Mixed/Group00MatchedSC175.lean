import MUB6Joint.Mixed.FourPlacedFromAllRoots
import MUB6Joint.Mixed.Group00Charts
import MUB6Joint.Mixed.AffineCertificate
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.SourceTube
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2

private theorem affine_for (i : Fin 4) : (Pilot.chart i).AffineExclusion := by
  unfold SourceRow.AffineExclusion
  simpa only [Pilot.entry_at] using four_exclude i

/-- Install the original affine exclusion in the original matched chart as a mixed atlas row. -/
noncomputable def certified (i : Fin 4) (c1 : Pilot.MatchedChart i) : Mixed.SeedBallCert :=
  (Pilot.chart i).ofAffine (affine_for i) c1

/-- The exact SC175 certificate excludes every matched Hadamard of each of the
four original Group00 charts once its physical matched field is available. -/
theorem excludes_chart (i : Fin 4) (c1 : Pilot.MatchedChart i) {K : Mat6}
    (had : Hadamard6.IsHadamard K) (w : Fin 4 → ℝ)
    (within : wnorm w ≤ ((Pilot.chart i).entry.2.val.radius : ℝ))
    (matched : MatchedO (Pilot.chart i).orient
      (seedOf ((fun j => ((Pilot.chart i).theta j : ℝ)) +
        ((Rat.castHom ℝ).mapMatrix (Pilot.chart i).frame).mulVec w)) K) :
    ¬ QuartetEdge K :=
  (Pilot.chart i).affine_excludes (affine_for i) c1 had w within matched

#print axioms excludes_chart
#print axioms certified
run_cmd do
  for decl in [``certified, ``excludes_chart] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.SourceTube
