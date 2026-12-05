module

public import Qatlib.Concepts.UnbiasedBases.ThreeBasis.MUBProductBases

/-!
oq_supports: mub6

# The matrix endpoint for the six-dimensional phase atlas

The phase atlas indexes matrix coordinates by the sum of two copies of `Fin 3`.
Transport arbitrary families in both directions, including all relative Gram
entries, and use the known three-basis construction to identify exactly what
four-basis exclusion would prove about the maximum.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Qatlib.Concepts.UnbiasedBases.ThreeBasis
open Qatlib.Foundations.PureStateMath

namespace QatlibDev.OpenQuestions.MUB6

/-- Matrix-family formulation used by the external atlas, with both unitarity equations. -/
def AdmitsMatrixFamily (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) : Prop :=
  ∃ U : Fin k → Matrix ι ι ℂ,
    (∀ r, U r * (U r)ᴴ = 1 ∧ (U r)ᴴ * U r = 1) ∧
      ∀ r s, r ≠ s → ∀ i j, Complex.normSq (((U r)ᴴ * U s) i j) = 1 / 6

private theorem transport_matrix_family {ι κ : Type}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {k : ℕ}
    (e : κ ≃ ι) (h : AdmitsMatrixFamily ι k) : AdmitsMatrixFamily κ k := by
  obtain ⟨U, hU, hGram⟩ := h
  refine ⟨fun r => (U r).submatrix e e, ?_, ?_⟩
  · intro r
    change (U r).submatrix e e * ((U r)ᴴ).submatrix e e = 1 ∧
      ((U r)ᴴ).submatrix e e * (U r).submatrix e e = 1
    simp only [Matrix.submatrix_mul_equiv, (hU r).1, (hU r).2, Matrix.submatrix_one_equiv,
      and_self]
  · intro r s hrs i j
    change Complex.normSq ((((U r)ᴴ).submatrix e e * (U s).submatrix e e) i j) = _
    rw [Matrix.submatrix_mul_equiv]
    exact hGram r s hrs (e i) (e j)

/-- Family sizes realized by six orthonormal columns per basis in ℂ⁶. -/
def attainableBasisCounts : Set ℕ :=
  {k | ∃ B : Fin k → Fin 6 → QState (Fin 6), IsFamily B}

/-- The sum-indexed matrix statement is equivalent to existence of genuine complete
orthonormal bases. Both directions are uniform in the number of bases. -/
theorem atlas_family_iff_columns (k : ℕ) :
    AdmitsMatrixFamily (Fin 3 ⊕ Fin 3) k ↔ k ∈ attainableBasisCounts := by
  constructor
  · intro h
    obtain ⟨U, hU, hg⟩ := transport_matrix_family (finSumFinEquiv (m := 3) (n := 3)).symm h
    refine ⟨fun r j i => U r i j, fun r => orthonormalColumns_of_unitary (U r)
      (Matrix.mem_unitaryGroup_iff'.mpr (hU r).2), ?_⟩
    intro r s hrs i j
    rw [inner_matrixColumns]
    exact hg r s hrs i j
  · rintro ⟨B, hB⟩
    apply transport_matrix_family (finSumFinEquiv (m := 3) (n := 3))
    refine ⟨fun r => columnMatrix (B r), ?_, ?_⟩
    · intro r
      have h := columnMatrix_mem_unitary (B r) (hB.1 r)
      exact ⟨Matrix.mem_unitaryGroup_iff.mp h, Matrix.mem_unitaryGroup_iff'.mp h⟩
    · intro r s hrs i j
      rw [columnMatrix_conjTranspose_mul_apply]
      exact hB.2 r s hrs i j

/-- Four-basis exclusion is exactly the outstanding upper bound for the maximum;
the lower bound is the previously proved explicit three-basis witness. -/
theorem greatest_three_iff_no_atlas_quartet :
    IsGreatest attainableBasisCounts 3 ↔ ¬ AdmitsMatrixFamily (Fin 3 ⊕ Fin 3) 4 := by
  constructor
  · intro h four
    have h4 : 4 ∈ attainableBasisCounts := (atlas_family_iff_columns 4).mp four
    have := h.2 h4
    omega
  · intro noFour
    refine ⟨threeBasesExist, ?_⟩
    rintro k ⟨b, hb⟩
    by_contra! h
    have h4 : 4 ≤ k := by omega
    apply noFour
    apply (atlas_family_iff_columns 4).mpr
    refine ⟨fun i => b (Fin.castLE h4 i), fun i => hb.1 (Fin.castLE h4 i), ?_⟩
    intro r s hrs i j
    apply hb.2 _ _ _ i j
    exact fun heq => hrs (Fin.castLE_injective h4 heq)

end QatlibDev.OpenQuestions.MUB6
