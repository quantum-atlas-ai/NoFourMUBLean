import MUB6Joint.Mixed.Seed3LeadingT1
import MUB6Joint.Mixed.Seed3T0Boundary
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace MUB6Joint.Seed3LeadingT1
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas
open MUB6Joint.MixedFourier.AffineCaps
open MUB6Joint.Seed3T0Boundary (Method)
open MUB6Joint.Seed3BallShell (ball)
open MUB6Joint.LeadingT1

theorem shell_matches (m : Method) : ChartMatches (ball m) (row 0).geometry.originalChart := by
  exact MUB6Joint.Seed3T0Boundary.shell_matches m

theorem cap18_to688 (m : Method)
    (other : (j : Mixed.Selected.Id) → j ≠ MUB6Joint.Seed3T0Boundary.source → Mixed.SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (target : ChartMatches (MUB6Joint.Seed3T0Boundary.install m other (dst 0)) (row 0).geometry.targetChart)
    {w : Fin 4 → ℝ}
    (sphere : wnorm w = (MUB6Joint.Seed3T0Boundary.install m other source).r)
    (hit : (MUB6Joint.Seed3CapHcover.publishedCaps 18).Hits
      (MUB6Joint.Seed3T0Boundary.install m other source).r w) :
    Mixed.EdgeX.SeedTargetEHolds (MUB6Joint.Seed3T0Boundary.install m other) Mixed.noRecords E source
      (.seed (.t1 (dst 0) 0 (blockPerm reverse3 (Equiv.refl I3)) (blockPerm reverse3 (Equiv.refl I3)))) w := by
  have hs : ChartMatches (MUB6Joint.Seed3T0Boundary.install m other source) (row 0).geometry.originalChart := by
    change ChartMatches (MUB6Joint.Seed3T0Boundary.install m other MUB6Joint.Seed3T0Boundary.source)
      (row 0).geometry.originalChart
    rw [MUB6Joint.Seed3T0Boundary.at_source]
    exact shell_matches m
  exact transfer _ E 0 hs target sphere hit

#print axioms cap18_to688
run_cmd do
  for d in [``shell_matches,``cap18_to688,``transfer] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.Seed3LeadingT1
