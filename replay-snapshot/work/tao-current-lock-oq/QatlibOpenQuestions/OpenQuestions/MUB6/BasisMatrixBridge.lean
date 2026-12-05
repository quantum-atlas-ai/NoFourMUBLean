module

public import QatlibOpenQuestions.OpenQuestions.MUB6.BasisMatrixData

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace QatlibDev.OpenQuestions.MUB6

/-- Relative Gram entries in a common complete basis are the original inner products. -/
theorem basis_coordinate_overlap {d : ℕ}
    (a b c : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (i j : Fin d) :
    ((basisCoordinateMatrix a b)ᴴ * basisCoordinateMatrix a c) i j =
      inner ℂ (b i) (c j) := by
  have hstar (x y : EuclideanSpace ℂ (Fin d)) :
      star (inner ℂ x y) = inner ℂ y x :=
    inner_conj_symm y x
  simp only [basisCoordinateMatrix, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, hstar]
  exact a.sum_inner_mul_inner (b i) (c j)

/-- Four arbitrary complete unbiased bases have unitary coordinate matrices in the
first basis, with precisely the original unbiased relative Gram entries. -/
theorem basis_mub_common_matrix_representation
    (b : Fin 4 → Basis6) (hb : BasisMUBFamily b) :
    let A : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ :=
      fun r => basisCoordinateMatrix (b 0) (b r)
    A 0 = 1 ∧
      (∀ r, A r ∈ Matrix.unitaryGroup (Fin 6) ℂ) ∧
      (∀ r s, r ≠ s → ∀ i j,
        Complex.normSq (((A r)ᴴ * A s) i j) = (1 / 6 : ℝ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · change (b 0).toBasis.toMatrix (b 0).toBasis = 1
    exact Module.Basis.toMatrix_self _
  · intro r
    exact (b 0).toMatrix_orthonormalBasis_mem_unitary (b r)
  · intro r s hrs i j
    rw [basis_coordinate_overlap]
    exact hb r s hrs i j

end QatlibDev.OpenQuestions.MUB6
