import NoFourMUBs.OQ.RecordFree
import NoFourMUBs.OQ.OrthonormalMaximum
import Lean.Util.CollectAxioms

/-! The maximum on complete orthonormal bases with the actual empty-record layout. -/
set_option autoImplicit false
set_option warningAsError true
open Hadamard6 NoFourMUBs.Step2 NoFourMUBs.Step2Topology
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.EdgeX QatlibDev.OpenQuestions.MUB6
namespace NoFourMUBs.OQ

theorem greatest_complete_three_of_recordFreeAtlas {σ ι : Type} [Finite σ] [Finite ι]
    (S : σ → SeedBallCert) (E : ι → NoFourMUBs.SeedAtlas.EdgeX.EdgeBallCert)
    (hs : ∀ j, Nonempty (SeedBoundaryCoverE S noRecords E j))
    (he : ∀ e, Nonempty (EdgeBoundaryCover S noRecords E e))
    (hf : ∃ e, CoveredMatrix (E e).Ball fourierHadamard.1)
    (htao : ∀ H, Hadamard6.IsHadamard H → IsTaoOrbit H → ¬ QuartetEdge H) :
    IsGreatest {n : ℕ | ∃ b : Fin n → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)),
      ∀ r s, r ≠ s → ∀ i j, Complex.normSq (inner ℂ (b r i) (b s j)) = 1/6} 3 := by
  change IsGreatest {n : ℕ | ∃ b : Fin n → Basis6, BasisMUBFamily b} 3
  have sets : {n : ℕ | MatrixCount n} = {n : ℕ | ∃ b : Fin n → Basis6, BasisMUBFamily b} :=
    Set.ext matrixCount_iff_complete
  rw [← sets]
  exact greatest_three_of_no_four (noFourMatrixBases_of_recordFreeAtlas S E hs he hf htao)

#print axioms greatest_complete_three_of_recordFreeAtlas
run_cmd
  for ax in (← Lean.collectAxioms ``greatest_complete_three_of_recordFreeAtlas) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the record-free maximum: {ax}"

end NoFourMUBs.OQ
