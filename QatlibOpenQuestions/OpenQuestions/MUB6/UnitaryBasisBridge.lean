module

public import QatlibOpenQuestions.OpenQuestions.MUB6.UnitaryBasisData
public import QatlibOpenQuestions.OpenQuestions.MUB6.BasisMatrixBridge

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace QatlibDev.OpenQuestions.MUB6

/-- The actual mapped standard basis has exactly the columns of its unitary matrix. -/
theorem basis_from_unitary_coordinates {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    basisCoordinateMatrix (EuclideanSpace.basisFun (Fin d) ℂ)
      (basisFromUnitary U hU) = U := by
  have hcol (j : Fin d) :
      basisFromUnitary U hU j = WithLp.toLp 2 (U.col j) := by
    change Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) U
        (EuclideanSpace.basisFun (Fin d) ℂ j) =
      WithLp.toLp 2 (U.col j)
    rw [EuclideanSpace.basisFun_apply]
    change WithLp.toLp 2 (U *ᵥ Pi.single j 1) = WithLp.toLp 2 (U.col j)
    rw [Matrix.mulVec_single_one]
  ext i j
  simp only [basisCoordinateMatrix, Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    hcol, Matrix.col_apply]

/-- The original inner products of constructed complete bases are their relative Gram entries. -/
theorem basis_from_unitary_inner {d : ℕ}
    (U V : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin d) :
    inner ℂ (basisFromUnitary U hU i) (basisFromUnitary V hV j) =
      (Uᴴ * V) i j := by
  have he := basis_coordinate_overlap (EuclideanSpace.basisFun (Fin d) ℂ)
    (basisFromUnitary U hU) (basisFromUnitary V hV) i j
  rw [basis_from_unitary_coordinates, basis_from_unitary_coordinates] at he
  exact he.symm

/-- A given three-unitary MUB matrix family realizes three actual complete bases. -/
theorem unitary_three_mub_basis_realization
    (U : Fin 3 → Matrix (Fin 6) (Fin 6) ℂ)
    (hU : ∀ r, U r ∈ Matrix.unitaryGroup (Fin 6) ℂ)
    (hMUB : ∀ r s, r ≠ s → ∀ i j,
      Complex.normSq (((U r)ᴴ * U s) i j) = (1 / 6 : ℝ)) :
    let b : Fin 3 → Basis6 := fun r => basisFromUnitary (U r) (hU r)
    BasisMUBFamily b ∧
      (∀ r, basisCoordinateMatrix (EuclideanSpace.basisFun (Fin 6) ℂ)
        (b r) = U r) := by
  dsimp only
  constructor
  · intro r s hrs i j
    rw [basis_from_unitary_inner]
    exact hMUB r s hrs i j
  · intro r
    exact basis_from_unitary_coordinates (U r) (hU r)

end QatlibDev.OpenQuestions.MUB6
