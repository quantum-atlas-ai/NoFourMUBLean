import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.TransposeGramBound
open Matrix
open scoped BigOperators

/-- A positive semidefinite complement to the smaller output Gram matrix bounds
the norm of the original rectangular map. -/
theorem of_psd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (c0 : 0 ≤ c)
    (h : (c^2 • (1 : Matrix (Fin m) (Fin m) ℝ) - A*Aᵀ).PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) : ‖A.toEuclideanLin x‖ ≤ c * ‖x‖ := by
  have transpose_energy (y : Fin m → ℝ) :
      (∑ j, ((Aᵀ *ᵥ y) j)^2) = y ⬝ᵥ ((A*Aᵀ) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec A]
    simp [dotProduct, pow_two]
  have adjoint_bound (y : Fin m → ℝ) :
      (∑ j, ((Aᵀ *ᵥ y) j)^2) ≤ c^2 * (∑ j, (y j)^2) := by
    have gram := h.dotProduct_mulVec_nonneg y
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, ← transpose_energy] at gram
    have yy : y ⬝ᵥ y = ∑ j, (y j)^2 := by simp [dotProduct,pow_two]
    rw [yy] at gram
    linarith only [gram]
  let y := A *ᵥ (fun j => x j)
  have cross : (∑ j, (y j)^2) = (Aᵀ *ᵥ y) ⬝ᵥ (fun j => x j) := by
    rw [dotProduct_comm (Aᵀ *ᵥ y), Matrix.dotProduct_transpose_mulVec]
    change (∑ j, (y j)^2) = ∑ j, y j * y j
    simp only [pow_two]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Aᵀ *ᵥ y) (fun j => x j)
  change ((Aᵀ *ᵥ y) ⬝ᵥ (fun j => x j))^2 ≤ _ at cs
  rw [← cross] at cs
  have sy : 0 ≤ ∑ j, (y j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sx : 0 ≤ ∑ j, (x j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg c0 (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change (∑ j, (y j)^2) ≤ _
  rcases sy.eq_or_lt with zero | pos
  · rw [← zero]
    positivity
  · have b := cs.trans (mul_le_mul_of_nonneg_right (adjoint_bound y) sx)
    exact le_of_mul_le_mul_left (a := ∑ j, (y j)^2) (by nlinarith only [b]) pos

/-- A rational LDL decomposition with nonnegative diagonal establishes the
Gram complement condition after casting. -/
theorem factor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) (c : ℝ) (c0 : 0 ≤ c)
    (positive : ∀ i, 0 ≤ d i)
    (identity : c^2 • (1 : Matrix (Fin m) (Fin m) ℝ) - A*Aᵀ = L * diagonal d * Lᵀ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖A.toEuclideanLin x‖ ≤ c * ‖x‖ := by
  apply of_psd A c c0 _ x
  rw [identity]
  have diag : (diagonal d).PosSemidef := Matrix.PosSemidef.diagonal positive
  have conj_eq : Lᴴ = Lᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]
  simpa only [conj_eq] using diag.mul_mul_conjTranspose_same L

#print axioms factor
run_cmd do
  for ax in ← Lean.collectAxioms ``factor do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TransposeGramBound
