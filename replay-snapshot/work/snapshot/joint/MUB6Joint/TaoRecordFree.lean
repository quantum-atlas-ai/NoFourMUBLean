import MUB6Joint.TaoColumns
import MUB6Joint
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoCanonicalSieve
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12FullPhysical
import NoFourMUBs.OQ.RecordFree
import Lean.Util.CollectAxioms

/-! The released record-free atlas and the three outstanding Tao refinement levels imply the unrestricted maximum. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.TaoRecordFree
open Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.EdgeX NoFourMUBs.Step2
open QatlibOpenQuestions.MUB6 TaoRefined
open QatlibDev.OpenQuestions.MUB6

/-- Three finite refinement classifications suffice for the entire Tao orbit in the original quartet model. -/
theorem tao (h24 : PhysicalClassification level24) (h48 : PhysicalClassification level48)
    (h96 : PhysicalClassification level96) :
    ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H :=
  TaoColumns.orbit (no_unbiased_basis_of_classifications TaoM12.all_originals_physical h24 h48 h96)

/-- In the released atlas there are 2,775 seed balls, a single Fourier edge ball and zero full records. -/
theorem greatest (S : Fin 2775 → SeedBallCert) (E : Fin 1 → EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE S NoFourMUBs.OQ.noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover S NoFourMUBs.OQ.noRecords E e))
    (hf : CoveredMatrix (E 0).Ball fourierHadamard.1)
    (h24 : PhysicalClassification level24) (h48 : PhysicalClassification level48)
    (h96 : PhysicalClassification level96) :
    IsGreatest {k : ℕ | ∃ b : Fin k → Basis6, BasisMUBFamily b} 3 := by
  apply greatest_complete_iff_no_atlas_quartet.mpr
  intro four
  apply NoFourMUBs.OQ.noFourMatrixBases_of_recordFreeAtlas S E hs he ⟨0,hf⟩ (tao h24 h48 h96)
  exact QatlibOpenQuestions.MUB6.Joint.same_four_bases.mp four

#print axioms greatest
run_cmd do
  for ax in ← Lean.collectAxioms ``greatest do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.TaoRecordFree
