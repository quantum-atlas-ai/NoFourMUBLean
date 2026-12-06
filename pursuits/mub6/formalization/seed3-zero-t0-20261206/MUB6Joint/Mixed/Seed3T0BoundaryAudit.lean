import MUB6Joint.Mixed.Seed3T0Boundary
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
namespace MUB6Joint.Seed3T0Boundary.Audit
open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas
open MUB6Joint.MixedFourier.AffineCaps

theorem original_positions :
    (List.finRange 14).map (fun i => (capIndex i).val) =
      [0,2,3,4,6,7,8,9,10,12,13,16,17,21] ∧
    (List.finRange 14).map (fun i => groupIndex i) =
      [9,3,11,14,2,0,4,34,20,17,8,47,30,27] ∧
    (List.finRange 14).map (fun i => (dst i).val.val) =
      [643,908,485,0,795,172,126,4,330,878,249,368,501,596] := by
  decide +kernel

/-- The independent consumer uses original cap 0 and actual target 643. -/
theorem cap0_to643 (method : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (target : ChartMatches (install method other (⟨643, by decide +kernel⟩ : Id)) (targetChart 0))
    (w : Fin 4 → ℝ) (hw : wnorm w = (install method other source).r)
    (hit : (MUB6Joint.Seed3CapHcover.publishedCaps 0).Hits (install method other source).r w) :
    SeedTargetEHolds (install method other) (Empty.elim : Empty → RecordCert) E source
      (.seed (.t0 (⟨643, by decide +kernel⟩ : Id) (fun _ => 0))) w :=
  transfers method other E 0 target w hw hit

#print axioms cap0_to643
run_cmd do
  for d in [``original_positions,``cap0_to643,``MUB6Joint.Seed3T0Boundary.transfers] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end MUB6Joint.Seed3T0Boundary.Audit
