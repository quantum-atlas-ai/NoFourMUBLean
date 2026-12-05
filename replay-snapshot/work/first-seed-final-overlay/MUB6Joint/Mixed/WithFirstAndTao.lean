import MUB6Joint.Mixed.FirstAtlasSlot
import MUB6Joint.Mixed.WithTaoCorrected
import MUB6Joint.CertifiedFirstSeed
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open NoFourMUBs.Step2 NoFourMUBs.Step2Topology NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibDev.OpenQuestions.MUB6

/-- Insert the original first ball, whose checked phase tree and physical graph exclude quartets. -/
noncomputable def rows_with_first (x : XExclusion (7/40)) (h : CorrectedFamily)
    (rest : (j : Fin 2775) → j ∉ Set.range ids → j ≠ 0 → SeedBallCert) : Fin 2775 → Mixed.SeedBallCert :=
  rows x (corrected_c1 h) (firstAndOthers MUB6Joint.CertifiedFirstSeed.certified rest)

/-- The atlas lookup at the published first index reads the concrete certified first ball. -/
theorem certified_at_first (x : XExclusion (7/40)) (h : CorrectedFamily)
    (rest : (j : Fin 2775) → j ∉ Set.range ids → j ≠ 0 → SeedBallCert) :
    rows_with_first x h rest 0 = Mixed.SeedBallCert.ofOriginal MUB6Joint.CertifiedFirstSeed.certified :=
  rows_at_first x (corrected_c1 h) MUB6Joint.CertifiedFirstSeed.certified rest

/-- The maximum consumer directly uses the checked first-ball certificate and Tao orbit exclusion. -/
theorem greatest_with_first_and_tao (x : XExclusion (7/40)) (h : CorrectedFamily)
    (rest : (j : Fin 2775) → j ∉ Set.range ids → j ≠ 0 → SeedBallCert)
    (E : Fin 1 → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE (rows_with_first x h rest) Mixed.noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover (rows_with_first x h rest) Mixed.noRecords E e)) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 :=
  greatest_with_tao x h (firstAndOthers MUB6Joint.CertifiedFirstSeed.certified rest) E hs he

#print axioms certified_at_first
#print axioms greatest_with_first_and_tao
run_cmd do
  for decl in [``certified_at_first, ``greatest_with_first_and_tao] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.MixedFourier.Pilot
