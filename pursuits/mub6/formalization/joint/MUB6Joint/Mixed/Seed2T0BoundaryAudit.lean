import MUB6Joint.Mixed.Seed2T0Boundary
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.Seed2T0Boundary.Audit
open NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas (Cap)
open MUB6Joint.MixedFourier.AffineCaps (ChartMatches)

/-- Import the semantic result at a concrete original cap, including its zero winding. -/
theorem cap1_to2428 (m : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (tgt : ChartMatches (install m other (dst 0)) (targetChart 0))
    (w : Fin 4 → ℝ) (boundary : wnorm w = (install m other source).r)
    (hit : (MUB6Joint.Seed2CapHcover.publishedCaps 1).Hits (install m other source).r w) :
    SeedTargetEHolds (install m other) emptyRecords E source (.seed (.t0 (dst 0) (fun _ => 0))) w :=
  transfers m other E 0 tgt w boundary hit

#print axioms cap1_to2428
#print axioms cover_of_remaining_t1
run_cmd do
  for decl in [``cap1_to2428, ``transfers, ``cover_of_remaining_t1] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.Seed2T0Boundary.Audit
