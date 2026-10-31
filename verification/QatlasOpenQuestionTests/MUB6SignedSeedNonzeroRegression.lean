import QuantumAlgorithmOpenQuestion.OpenQuestions.MUB6.SignedSeedSourceCover
import QatlasOpenQuestionTests.MUB6CompletionFixture
open QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb

/-! Regression-only genuine one-parameter Hadamard inputs, not a new MUB family. -/
set_option autoImplicit false
set_option warningAsError true
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open QuantumAlgorithm.OpenQuestions.MUB6
open QuantumAlgorithm.OpenQuestions.MUB6.SignedSeed
namespace QuantumAlgorithm.Tests.MUB6SignedSeedNonzero

private theorem cons_five {α : Type*} {n : ℕ} (x : α) (u : Fin (n+5) → α) :
    Matrix.vecCons x u (5 : Fin (n+6)) = u (4 : Fin (n+5)) := rfl
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.cons_val_four cons_five

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable def L (z : ℂ) : Matrix (Fin 6) (Fin 6) ℂ := fun i j =>
  if i.val=2 then (if j.val=2 then (1+z)/2 else if j.val=4 then (1-z)/2 else 0)
  else if i.val=4 then (if j.val=4 then (1+z)/2 else if j.val=2 then (1-z)/2 else 0)
  else if i.val=j.val then 1 else 0

lemma L_gram (z : ℂ) (hz : Complex.normSq z=1) :
    (L z)ᴴ*L z = (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have hz' : z.re*z.re+z.im*z.im=1 := hz
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [L, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.conj_re, Complex.conj_im] <;> nlinarith

noncomputable def H (z : ℂ) := L z * MUB6CompletionFixture.H
lemma H_entries (z : ℂ) (i j : Fin 6) : H z i j =
    if (i.val=2 ∨ i.val=4) ∧ (j.val=1 ∨ j.val=4 ∨ j.val=5)
    then z*MUB6CompletionFixture.H i j else MUB6CompletionFixture.H i j := by
  simp only [H, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [L, MUB6CompletionFixture.H, Fin.sum_univ_succ] <;> ring
lemma base_flat (i j : Fin 6) : Complex.normSq (MUB6CompletionFixture.H i j)=1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [MUB6CompletionFixture.H, MUB6CompletionFixture.omega,
      MUB6CompletionFixture.omegaBar, Complex.normSq_apply,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [MUB6CompletionFixture.sqrt3_sq]
lemma H_flat (z : ℂ) (hz : Complex.normSq z=1) (i j : Fin 6) :
    Complex.normSq (H z i j)=1 := by
  rw [H_entries]
  split_ifs <;> simp [Complex.normSq_mul, hz, base_flat]
lemma H_column_gram (z : ℂ) (hz : Complex.normSq z=1) :
    (H z)ᴴ*H z = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  unfold H
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (L z)ᴴ,
    L_gram z hz, Matrix.one_mul]
  exact MUB6CompletionFixture.H_column_gram
lemma H_row_gram (z : ℂ) (hz : Complex.normSq z=1) :
    H z*(H z)ᴴ = (6 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have hl : L z*(L z)ᴴ=1 := (mul_eq_one_comm).mp (L_gram z hz)
  unfold H
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc MUB6CompletionFixture.H,
    MUB6CompletionFixture.H_row_gram, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, hl]

def displacement (theta : ℝ) (k : Fin 9) : ℝ :=
  if k.val=5 ∨ k.val=7 then theta else 0
lemma displacement_energy (theta : ℝ) :
    (∑ k, displacement theta k ^ 2)=2*theta^2 := by
  norm_num [displacement, Fin.sum_univ_succ]
  ring
lemma E_match (theta : ℝ) : completionBlockE (H (radianPhase theta)) =
    seedBlockE ((-1 : ℂ)*Complex.exp (Complex.I*(displacement theta 0 : ℂ))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [completionBlockE, Matrix.submatrix_apply, H_entries,
      displacement, seedBlockE, MUB6CompletionFixture.H, Fin.castAdd, Fin.natAdd, Fin.castLE]
lemma B_match (theta : ℝ) : completionBlockB (H (radianPhase theta)) =
    seedBlockB (fun j : Fin 4 => signs j *
      Complex.exp (Complex.I*(displacement theta (Fin.castAdd 4 j).succ : ℂ))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [completionBlockB, Matrix.submatrix_apply, H_entries,
      displacement, seedBlockB, signs, MUB6CompletionFixture.H, Fin.castAdd, Fin.natAdd, Fin.castLE]
lemma C_match (theta : ℝ) : completionBlockC (H (radianPhase theta)) =
    seedBlockC (fun j : Fin 4 => signs j *
      Complex.exp (Complex.I*(displacement theta (Fin.natAdd 4 j).succ : ℂ))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [completionBlockC, Matrix.submatrix_apply, H_entries,
      displacement, seedBlockC, signs, MUB6CompletionFixture.H, radianPhase,
      Fin.castAdd, Fin.natAdd, Fin.castLE]

/-- Actual nonzero displacement, not merely a positive budget at the center. -/
theorem nonzero_source_kept :
    ∃ ja : Fin 128, ∃ jt : Fin 64, ∃ jb jc : Fin 256,
      24 ≤ jt.val ∧ jt.val ≤ 39 ∧
      let U := unitaryRadianMatrix
        (2*Real.pi*(((ja.val : ℝ)+1/2)/256)) (mixAngle jt)
        (2*Real.pi*(((jb.val : ℝ)+1/2)/256))
        (2*Real.pi*(((jc.val : ℝ)+1/2)/256))
      QuantumAlgorithm.Concepts.SpectralSketch.SpectrumPerturb.spectralFrobenius
        (completionBlockD (H (radianPhase (1/64)))-comparison U) < 1/8 := by
  have hz := phase_normSq (1/64)
  exact actual_source_covered_by_surviving_cells (H (radianPhase (1/64)))
    (displacement (1/64)) (H_flat _ hz) (H_column_gram _ hz) (H_row_gram _ hz)
    (by rw [displacement_energy]; norm_num) (E_match _) (B_match _) (C_match _)

example : displacement (1/64) 5 ≠ 0 := by norm_num [displacement]

lemma moved_source_ne_center : H (radianPhase (1/64)) ≠ MUB6CompletionFixture.H := by
  intro he
  have hx := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M 2 1) he
  change H (radianPhase (1/64)) 2 1 = MUB6CompletionFixture.H 2 1 at hx
  rw [H_entries] at hx
  norm_num [MUB6CompletionFixture.H] at hx
  have hi := congrArg Complex.im hx
  have hz : Real.sin (1/64 : ℝ)=0 := by
    simpa [radianPhase, Complex.exp_im] using hi
  have hp : 0 < Real.sin (1/64 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  linarith

end QuantumAlgorithm.Tests.MUB6SignedSeedNonzero
#print axioms QuantumAlgorithm.Tests.MUB6SignedSeedNonzero.nonzero_source_kept
