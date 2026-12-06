import MUB6Joint.Mixed.Seed2C2Assembly
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
noncomputable section

namespace MUB6Joint.Seed2C2Assembly.Audit
open NoFourMUBs NoFourMUBs.SeedAtlas
open NoFourMUBs.SeedAtlas.Mixed.EdgeX
open MUB6Joint.Seed2T0Boundary (Id Method source install capIndex)
open MUB6Joint.Seed2CapHcover (publishedCaps)

/-- Independently check the disjoint enumeration of *original* cap numbers. -/
theorem all_24 :
    (List.ofFn capIndex ++ List.ofFn Seed2LeadingT1.cap ++ List.ofFn oppositeCap).Nodup ∧
    (∀ i : Fin 24, i ∈ List.ofFn capIndex ++ List.ofFn Seed2LeadingT1.cap ++ List.ofFn oppositeCap) ∧
    List.ofFn (fun i => (oppositeCap i).val) = [11,18,19,21,23] := by decide +kernel

/-- Plain downstream consumer type with exactly the concrete selected source and edge family. -/
theorem accepts_cover (m : Method) (other : (j : Id) → j ≠ source → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (charts : ExternalMatches (install m other)) (remainingFive : FiveTransfers (install m other) E) :
    Nonempty (SeedBoundaryCoverE (install m other) Mixed.noRecords E source) :=
  ⟨cover m other E charts remainingFive⟩

/-- The signed original nonleading claim at cap 18 is required on real boundary points. -/
theorem remaining18 (S : Id → Mixed.SeedBallCert) (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (h : FiveTransfers S E) (w : Fin 4 → ℝ) (hit : (publishedCaps 18).Hits (S source).r w)
    (hw : wnorm w = (S source).r) :
    SeedTargetEHolds S Mixed.noRecords E source (releasedTarget (oppositeSlot 1)) w :=
  h.cap18_to501 w hit hw

#print axioms all_24
#print axioms accepts_cover
run_cmd do
  for name in [``all_24, ``remaining18, ``accepts_cover, ``Seed2T0Boundary.transfers,
      ``Seed2LeadingT1.transfer_shell, ``Seed2CapHcover.shell_hcover, ``Seed2C2Assembly.cover] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.Seed2C2Assembly.Audit
