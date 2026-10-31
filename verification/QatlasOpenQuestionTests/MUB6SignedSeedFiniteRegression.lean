import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedFiniteSourceCover
import QatlasOpenQuestionTests.MUB6SignedSeedNonzeroRegression
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6
open QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed
namespace QuantumAlgorithm.Tests.MUB6SignedSeedFinite

example : (Finset.univ.filter
    (fun b : Fin 2 → Fin 2 → Bool => goodSigns b=true)).card=8 := eight_signs

example : ¬ goodSigns (fun _ _ => true)=true := by decide
example : goodSigns (fun i j => !(i=1 && j=1))=true := by decide

example : realBalanced ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [realBalanced, Matrix.mul_apply, Matrix.star_apply,
      Fin.sum_univ_two, ← sq, rC_sq]

/-- The old paired mixing lower bounds do not reject this real unitary. -/
example : (11/32 : ℝ) ≤ Complex.normSq (realBalanced 0 0) ∧
    (11/32 : ℝ) ≤ Complex.normSq (realBalanced 0 1) := by
  norm_num [realBalanced, Complex.normSq_apply]
  nlinarith [r_sq]

/-- The new actual energy rejects every flat matrix within the closed budget. -/
example (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hA : ∀ i j, Complex.normSq (A i j)=1) :
    ¬ QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius (A-comparison realBalanced)≤1/8 := by
  intro hd
  have h := flatEnergy_bound A (comparison realBalanced) (1/8) hA hd
  rw [realBalanced_energy] at h
  norm_num at h

example (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (∀ i j, Complex.normSq (comparison U i j)=1) ↔
      ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b=true ∧ U=vertex b :=
  exact_flat_comparison_iff U hU

/-- Reuse the already proven genuinely displaced source; no center-only test. -/
example :
    ∃ b : Fin 2 → Fin 2 → Bool, goodSigns b=true ∧
      vertex b ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD (MUB6SignedSeedNonzero.H (radianPhase (1/64)))-comparison (vertex b))
        ≤ (8+17*Real.sqrt 6)/64 := by
  have hz := phase_normSq (1/64)
  exact actual_source_covered_by_eight_centers
    (MUB6SignedSeedNonzero.H (radianPhase (1/64)))
    (MUB6SignedSeedNonzero.displacement (1/64))
    (MUB6SignedSeedNonzero.H_flat _ hz)
    (MUB6SignedSeedNonzero.H_column_gram _ hz)
    (MUB6SignedSeedNonzero.H_row_gram _ hz)
    (by rw [MUB6SignedSeedNonzero.displacement_energy]; norm_num)
    (MUB6SignedSeedNonzero.E_match _) (MUB6SignedSeedNonzero.B_match _)
    (MUB6SignedSeedNonzero.C_match _)

example : (2+(1/8 : ℝ))*(1/8)=17/64 := by norm_num
example : (17/64 : ℝ)<1 := by norm_num
example : ¬(2+(1 : ℝ))*1<1 := by norm_num

#print axioms comparison_energy_identity
#print axioms near_unitary_vertices
#print axioms exact_flat_comparison_iff
#print axioms actual_source_covered_by_eight_centers
end QuantumAlgorithm.Tests.MUB6SignedSeedFinite
