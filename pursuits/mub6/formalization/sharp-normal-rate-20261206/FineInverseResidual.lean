import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0.Fine

open NormalGram (K N)
open NormalGram.Seed0

theorem inverse_residual (A : Matrix K N ℝ) (W0 : Matrix N K ℝ)
    (hA : IsUnit (Aᵀ*A).det) (M e : ℝ) (hM : 0 ≤ M)
    (inv : Op ((Aᵀ*A)⁻¹) M) (res : Op (Aᵀ-(Aᵀ*A)*W0) e) :
    Op (canonicalLeft A-W0) (M*e) := by
  have identity : canonicalLeft A-W0 = (Aᵀ*A)⁻¹*(Aᵀ-(Aᵀ*A)*W0) := by
    rw [canonicalLeft,Matrix.mul_sub,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hA,Matrix.one_mul]
  intro x
  rw [identity,←Matrix.mulVec_mulVec,mul_assoc]
  exact (inv _).trans (mul_le_mul_of_nonneg_left (res x) hM)

#print axioms inverse_residual
run_cmd do
  for ax in ← Lean.collectAxioms ``inverse_residual do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.NormalGram.Seed0.Fine
