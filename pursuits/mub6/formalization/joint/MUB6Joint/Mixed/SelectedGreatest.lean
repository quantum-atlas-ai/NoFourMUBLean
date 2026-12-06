import MUB6Joint.Mixed.SelectedTargets.Core
import MUB6Joint.Mixed.RecordFree
import QatlibOpenQuestions.OpenQuestions.MUB6.CompleteAtlasMaximum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.SeedAtlas.Mixed.Selected
open Hadamard6 QatlibDev.OpenQuestions.MUB6
open Set NoFourMUBs.Step2 NoFourMUBs.Step2Topology
open NoFourMUBs.SeedAtlas.Mixed.EdgeX

/-- A selected finite atlas suffices for exactly the original unrestricted
maximum. No certificate on any omitted original source index is a premise.
The geometric boundary cover/transfer and local exclusion fields remain
explicit and must be supplied for each retained ball. -/
theorem greatest_of_selected_covers (S : Id → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE S noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover S noRecords E e))
    (hf : CoveredMatrix (E 0).Ball fourierHadamard.1)
    (tao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  apply greatest_complete_iff_no_atlas_quartet.mpr
  intro four
  exact noFourMatrixBases_of_recordFreeAtlas S E hs he ⟨0,hf⟩ tao four

#print axioms greatest_of_selected_covers
run_cmd do
  for ax in ← Lean.collectAxioms ``greatest_of_selected_covers do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.SeedAtlas.Mixed.Selected
