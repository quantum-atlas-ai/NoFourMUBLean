import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedSourceCover
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6
open QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed
namespace QuantumAlgorithm.Tests.MUB6SignedSeedCellRegression

/-- Kernel computation of the actual rejected mixing indices, not sampled angles. -/
example : ((List.finRange 64).filter rejectMixing).length = 48 := by decide
example : rejectMixing 23 = true ∧ rejectMixing 24 = false ∧
    rejectMixing 39 = false ∧ rejectMixing 40 = true := by decide
example : (128*48*256*256 : ℕ)=402653184 ∧
    (128*16*256*256 : ℕ)=134217728 := by norm_num
example (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 2) : budget (1/32) x < 1/8 :=
  (budget_small (1/32) x (by norm_num) le_rfl hx hx2).2

/-- Closed angular slab including its endpoint, with all other phases arbitrary. -/
example (A : Matrix (Fin 4) (Fin 4) ℂ) (a b c : ℝ)
    (h : ∀ i j, Complex.normSq (A i j)=1) :
    ¬ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
      (A-comparison (unitaryRadianMatrix a (7/12) b c)) ≤ 1/8 :=
  small_mixing_excluded A a (7/12) b c (by norm_num) h

#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.actual_source_covered_by_surviving_cells
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.rejected_cell_has_no_flat_completion
#print axioms QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed.budget_small
end QuantumAlgorithm.Tests.MUB6SignedSeedCellRegression
