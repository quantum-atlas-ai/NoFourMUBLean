import NoFourMUBs.OQ.PublishedThree
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-! Three explicit unitary column bases in exactly the native atlas coordinates. -/

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix
namespace NoFourMUBs.OQ

def MatrixCount (k : ℕ) : Prop :=
  ∃ U : Fin k → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ,
    (∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1) ∧
    ∀ r s, r ≠ s → ∀ i j, Complex.normSq (((U r)ᴴ * U s) i j) = 1/6

open PublishedThree

private abbrev M6 := Matrix (Fin 6) (Fin 6) ℂ
private noncomputable def scale : ℝ := Real.sqrt (1/6 : ℝ)
private noncomputable def normalized (A : M6) : M6 := (scale : ℂ) • A

private theorem scaleSq : scale^2 = 1/6 := Real.sq_sqrt (by norm_num)
private theorem scaleGram : star (scale : ℂ) * scale = 1/6 := by
  change (starRingEnd ℂ) (scale : ℂ) * (scale : ℂ) = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_ofReal, ← pow_two, scaleSq]
  norm_num

private theorem relative (A B : M6) : (normalized A)ᴴ * normalized B = (1/6 : ℂ) • (Aᴴ * B) := by
  rw [normalized, normalized, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, scaleGram]

private theorem unitary (A : M6) (h : Aᴴ * A = (6:ℂ) • 1) :
    normalized A * (normalized A)ᴴ = 1 ∧ (normalized A)ᴴ * normalized A = 1 := by
  have right : (normalized A)ᴴ * normalized A = 1 := by
    rw [relative, h, smul_smul]
    norm_num
  have hu : normalized A ∈ Matrix.unitaryGroup (Fin 6) ℂ := Matrix.mem_unitaryGroup_iff'.mpr right
  exact ⟨Matrix.mem_unitaryGroup_iff.mp hu, right⟩

private theorem flat (A : M6) (h : ∀ i j, Complex.normSq (A i j) = 1) (i j : Fin 6) :
    Complex.normSq (((1:M6)ᴴ * normalized A) i j) = 1/6 := by
  rw [Matrix.conjTranspose_one, Matrix.one_mul]
  change Complex.normSq ((scale : ℂ) * A i j) = _
  rw [Complex.normSq_mul, h, mul_one, Complex.normSq_ofReal, ← pow_two, scaleSq]

private theorem hk_overlap (i j : Fin 6) :
    Complex.normSq (((normalized H)ᴴ * normalized K) i j) = 1/6 := by
  rw [relative]
  change Complex.normSq ((1/6 : ℂ) * (Hᴴ * K) i j) = _
  rw [Complex.normSq_mul, HK_entry_normSq]
  norm_num

private theorem swapped (A B : M6) (i j : Fin 6) :
    Complex.normSq ((Aᴴ * B) i j) = Complex.normSq ((Bᴴ * A) j i) := by
  have mat : (Bᴴ * A)ᴴ = Aᴴ * B := by simp
  rw [← mat, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]

private noncomputable def triple : Fin 3 → M6 := ![1, normalized H, normalized K]

theorem three_matrix_bases : MatrixCount 3 := by
  let e := finSumFinEquiv (m := 3) (n := 3)
  refine ⟨fun r => (triple r).submatrix e e, ?_, ?_⟩
  · intro r
    have hu : triple r * (triple r)ᴴ = 1 ∧ (triple r)ᴴ * triple r = 1 := by
      fin_cases r
      · simp [triple]
      · exact unitary H H_gram
      · exact unitary K K_gram
    change (triple r).submatrix e e * ((triple r)ᴴ).submatrix e e = 1 ∧
      ((triple r)ᴴ).submatrix e e * (triple r).submatrix e e = 1
    simp only [Matrix.submatrix_mul_equiv, hu.1, hu.2, Matrix.submatrix_one_equiv, and_self]
  · intro r s ne i j
    change Complex.normSq ((((triple r)ᴴ).submatrix e e * (triple s).submatrix e e) i j) = _
    rw [Matrix.submatrix_mul_equiv]
    change Complex.normSq (((triple r)ᴴ * triple s) (e i) (e j)) = _
    fin_cases r <;> fin_cases s
    · exact (ne rfl).elim
    · exact flat H H_entry_normSq _ _
    · exact flat K K_entry_normSq _ _
    · rw [swapped]
      exact flat H H_entry_normSq _ _
    · exact (ne rfl).elim
    · exact hk_overlap _ _
    · rw [swapped]
      exact flat K K_entry_normSq _ _
    · rw [swapped]
      exact hk_overlap _ _
    · exact (ne rfl).elim


/-- Restrict any larger unitary family to four columns of bases. -/
theorem greatest_three_of_no_four (noFour : ¬ MatrixCount 4) :
    IsGreatest {k : ℕ | MatrixCount k} 3 := by
  refine ⟨three_matrix_bases, ?_⟩
  rintro k ⟨U, hu, hg⟩
  by_contra! gt
  have h : 4 ≤ k := by omega
  apply noFour
  refine ⟨fun i => U (Fin.castLE h i), fun i => hu (Fin.castLE h i), ?_⟩
  intro r s ne i j
  exact hg _ _ (fun eq => ne (Fin.castLE_injective h eq)) i j

run_cmd
  for ax in (← Lean.collectAxioms ``greatest_three_of_no_four) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the three-basis witness: {ax}"

end NoFourMUBs.OQ
