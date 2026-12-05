import NoFourMUBs.OQ.Greatest
import QatlibOpenQuestions.OpenQuestions.MUB6.UnitaryBasisBridge
import Lean.Util.CollectAxioms

/-! The native atlas implies the maximum on actual complete complex orthonormal bases. -/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix
open QatlibDev.OpenQuestions.MUB6

namespace NoFourMUBs.OQ

theorem matrixCount_iff_complete (k : ℕ) :
    MatrixCount k ↔ ∃ b : Fin k → Basis6, BasisMUBFamily b := by
  let e := finSumFinEquiv (m := 3) (n := 3)
  let std := EuclideanSpace.basisFun (Fin 6) ℂ
  constructor
  · rintro ⟨U, hu, hg⟩
    let V := fun r => (U r).submatrix e.symm e.symm
    have hv (r : Fin k) : V r ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      change ((U r)ᴴ).submatrix e.symm e.symm * (U r).submatrix e.symm e.symm = 1
      rw [Matrix.submatrix_mul_equiv, (hu r).2, Matrix.submatrix_one_equiv]
    refine ⟨fun r => basisFromUnitary (V r) (hv r), ?_⟩
    intro r s hrs i j
    rw [basis_from_unitary_inner]
    change Complex.normSq ((((U r)ᴴ).submatrix e.symm e.symm * (U s).submatrix e.symm e.symm) i j) = _
    rw [Matrix.submatrix_mul_equiv]
    exact hg r s hrs (e.symm i) (e.symm j)
  · rintro ⟨b, hb⟩
    let V := fun r => basisCoordinateMatrix std (b r)
    have hv (r : Fin k) : V r ∈ Matrix.unitaryGroup (Fin 6) ℂ :=
      std.toMatrix_orthonormalBasis_mem_unitary (b r)
    refine ⟨fun r => (V r).submatrix e e, ?_, ?_⟩
    · intro r
      have left : V r * (V r)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hv r)
      have right : (V r)ᴴ * V r = 1 := Matrix.mem_unitaryGroup_iff'.mp (hv r)
      change (V r).submatrix e e * ((V r)ᴴ).submatrix e e = 1 ∧
        ((V r)ᴴ).submatrix e e * (V r).submatrix e e = 1
      simp only [Matrix.submatrix_mul_equiv, left, right, Matrix.submatrix_one_equiv, and_self]
    · intro r s hrs i j
      change Complex.normSq ((((V r)ᴴ).submatrix e e * (V s).submatrix e e) i j) = _
      rw [Matrix.submatrix_mul_equiv]
      change Complex.normSq (((basisCoordinateMatrix std (b r))ᴴ * basisCoordinateMatrix std (b s)) (e i) (e j)) = _
      rw [basis_coordinate_overlap]
      exact hb r s hrs (e i) (e j)

/-- No arithmetic or analytic assumption beyond the published atlas object is added. -/
theorem greatest_complete_three_of_certificate (C : SeedAtlas.EdgeX.EdgeAtlasCertificate) :
    IsGreatest {n : ℕ | ∃ b : Fin n → OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)),
      ∀ r s, r ≠ s → ∀ i j, Complex.normSq (inner ℂ (b r i) (b s j)) = 1/6} 3 := by
  change IsGreatest {n : ℕ | ∃ b : Fin n → Basis6, BasisMUBFamily b} 3
  have sets : {n : ℕ | MatrixCount n} = {n : ℕ | ∃ b : Fin n → Basis6, BasisMUBFamily b} :=
    Set.ext matrixCount_iff_complete
  rw [← sets]
  exact greatest_three_of_certificate C

#print axioms greatest_complete_three_of_certificate
run_cmd
  for ax in (← Lean.collectAxioms ``greatest_complete_three_of_certificate) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the exact complete-basis maximum: {ax}"

end NoFourMUBs.OQ
