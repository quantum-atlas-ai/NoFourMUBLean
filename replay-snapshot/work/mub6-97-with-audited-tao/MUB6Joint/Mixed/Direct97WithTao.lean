import MUB6Joint.Mixed.Direct97Coverage
import MUB6Joint.TaoExclusion
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.Direct97
open NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.Step2Topology Hadamard6
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibDev.OpenQuestions.MUB6

/-- The original Fourier rows and the checked Tao orbit both enter the global atlas proof. -/
theorem greatest_with_tao (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (rows c1 other) Mixed.noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (rows c1 other) Mixed.noRecords E e)) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 :=
  greatest c1 other E hs he MUB6Joint.tao_excludes

#print axioms greatest_with_tao
run_cmd do
  for ax in ← Lean.collectAxioms ``greatest_with_tao do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.Direct97
