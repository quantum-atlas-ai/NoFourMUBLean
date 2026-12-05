module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! OQ local candidate. A matrix with at most one nonzero entry in
each row and column is a contraction when every entry has modulus at
most one. The proof uses the L2 operator norm, including empty spaces. -/
set_option autoImplicit false
namespace Qatlib.PartialMatchingNormCandidate
open Matrix
open scoped Matrix.Norms.L2Operator

theorem norm_le_one {I J : Type} [Fintype I] [Fintype J]
    [_decidableI : DecidableEq I] [DecidableEq J] (A : Matrix I J ℂ)
    (hrow : ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j=k)
    (hcol : ∀ i k j, A i j ≠ 0 → A k j ≠ 0 → i=k)
    (hentry : ∀ i j, ‖A i j‖ ≤ 1) : ‖A‖ ≤ 1 := by
  let d : J → ℂ := fun j => ∑ i, star (A i j)*A i j
  have hgram : Aᴴ*A=diagonal d := by
    ext j k
    by_cases h : j=k
    · subst k
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,d]
    · rw [Matrix.diagonal_apply_ne _ h]
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hj : A i j=0
      · simp [hj]
      · have hk : A i k=0 := by
          by_contra hk
          exact h (hrow i j k hj hk)
        simp [hk]
  have hd : ‖d‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro j
    by_cases hex : ∃ i, A i j ≠ 0
    · obtain ⟨i,hi⟩ := hex
      have he : d j=star (A i j)*A i j := by
        dsimp only [d]
        apply Finset.sum_eq_single i
        · intro k _ hki
          have hk : A k j=0 := by
            by_contra hk
            exact hki (hcol k i j hk hi)
          simp [hk]
        · simp
      rw [he,norm_mul,norm_star]
      nlinarith [hentry i j,norm_nonneg (A i j)]
    · have hz : ∀ i, A i j=0 := by simpa using hex
      simp [d,hz]
  have hh : ‖A‖*‖A‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,hgram,Matrix.l2_opNorm_diagonal]
    exact hd
  nlinarith [norm_nonneg A]

#print axioms norm_le_one
end Qatlib.PartialMatchingNormCandidate
