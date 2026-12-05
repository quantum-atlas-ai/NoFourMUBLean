import MUB6Joint.Mixed.CorrectedCoverage
import MUB6Joint.TaoExclusion
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibDev.OpenQuestions.MUB6
open MUB6Joint.PilotBox.Envelope

/-- The corrected atlas consumer uses the checked physical Tao orbit exclusion directly. -/
theorem greatest_with_tao (x : XExclusion (7/40)) (h : CorrectedFamily)
    (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (rows x (corrected_c1 h) other) Mixed.noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (rows x (corrected_c1 h) other) Mixed.noRecords E e)) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 :=
  greatest_of_corrected x h other E hs he MUB6Joint.tao_excludes

#print axioms greatest_with_tao
run_cmd do
  for ax in ← Lean.collectAxioms ``greatest_with_tao do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.Pilot
