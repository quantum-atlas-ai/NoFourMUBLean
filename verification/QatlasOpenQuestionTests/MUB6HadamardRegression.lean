import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.ComplexHadamardTriple
open QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis

namespace Tests.MUB6HadamardRegression
open QuantumAlgorithm QuantumAlgorithm.MUB
open scoped Matrix

example : FourBasesExist ↔ ∃ H K L : MatrixSix,
    IsDephasedHadamardTriple H K L := fourBasesExist_iff_dephasedHadamardTriple

example : FourBasesExist ↔ ∃ X : Matrix (Fin 5) (Fin 5) ℂ,
    ∃ Y Z : Matrix (Fin 5) (Fin 6) ℂ, ReducedHadamardSystem X Y Z :=
  fourBasesExist_iff_reducedHadamardSystem

example (H K L : MatrixSix) (h : IsHadamardTriple H K L) : FourBasesExist :=
  fourBasesExist_iff_unbiasedTriple.mpr
    ⟨normalizeHadamard H, normalizeHadamard K, normalizeHadamard L,
      (isUnbiasedTriple_normalizeHadamard_iff H K L).mpr h⟩

-- The two independent normalization factors must not be conflated.
example : Complex.normSq (normalizeHadamard (1 : MatrixSix) 0 0) = (1 : ℝ) / 6 := by
  rw [normSq_normalizeHadamard_entry]
  norm_num

example : Complex.normSq (((normalizeHadamard (1 : MatrixSix))ᴴ *
    normalizeHadamard (1 : MatrixSix)) 0 0) = (1 : ℝ) / 36 := by
  rw [normSq_normalizeHadamard_relative]
  norm_num

-- Counting actual retained coordinates, rather than a heuristic dimension estimate.
example : Fintype.card (((Fin 5 × Fin 5) ⊕ (Fin 5 × Fin 6) ⊕
    (Fin 5 × Fin 6)) × Bool) = 170 := by norm_num

example (X : Matrix (Fin 5) (Fin 5) ℂ) (j : Fin 6) :
    extendDephasedFirst X 0 j = 1 := rfl
example (X : Matrix (Fin 5) (Fin 5) ℂ) (i : Fin 6) :
    extendDephasedFirst X i 0 = 1 := by
  refine Fin.cases ?_ (fun a => ?_) i <;> rfl

-- Unit entry moduli alone cannot certify an orthogonal matrix.
example : ¬ ReducedHadamardSystem (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) := by
  intro h
  have hh := h.1
  have hp := congrArg (fun A : MatrixSix => A 0 1) hh
  norm_num [extendDephasedFirst, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_succ] at hp
  simp only [show (1 : Fin 6) = (0 : Fin 5).succ by decide, Fin.cases_succ] at hp
  norm_num at hp

example (X : Matrix (Fin 5) (Fin 5) ℂ) (Y Z : Matrix (Fin 5) (Fin 6) ℂ)
    (h : ReducedHadamardSystem X Y Z) (i j : Fin 5) :
    |(X i j).re| ≤ 1 ∧ |(X i j).im| ≤ 1 :=
  component_bounds_of_normSq_one _ ((reducedHadamardSystem_normSq h).1 i j)

#print axioms QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normalizeHadamard_unitary_iff
#print axioms QuantumAlgorithm.OpenQuestions.Mub6Maximum.ThreeBasis.normSq_normalizeHadamard_relative
#print axioms QuantumAlgorithm.MUB.isUnbiasedTriple_normalizeHadamard_iff
#print axioms QuantumAlgorithm.MUB.fourBasesExist_iff_dephasedHadamardTriple
#print axioms QuantumAlgorithm.MUB.fourBasesExist_iff_reducedHadamardSystem
#print axioms QuantumAlgorithm.MUB.reducedHadamardSystem_normSq
#print axioms QuantumAlgorithm.MUB.component_bounds_of_normSq_one

end Tests.MUB6HadamardRegression
