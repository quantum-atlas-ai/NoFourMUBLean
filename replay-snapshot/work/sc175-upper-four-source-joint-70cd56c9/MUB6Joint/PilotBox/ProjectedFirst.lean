import MUB6Joint.PilotBox.FirstOrderGram
import MUB6Joint.PilotBox.ProjectedTensorBox
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.ProjectedFirst
open Matrix TangentArithmetic
open QatlibOpenQuestions.MUB6.SeedAtlas
open DirectDifference (centerProducts rowDerivative)
open HigherJets (project)

/-- The first derivative uses the original real and imaginary channels without interchange. -/
def numerators {n : ℕ} (a : Grid n) : ProjectedTensorBox.Products n :=
  fun p k j => rowDifference a p k j

/-- Combining the first Gram derivative and rational projection gives the same
integer-product representation used by the higher projected tensors. -/
theorem matrix_eq {n : ℕ} (H : Matrix (Fin 6) (Fin 6) ℂ)
    (w : Inverse) (a : Grid n) (den : ℤ) (hn : den ≠ 0) :
    TangentDefect.leftMatrix w * Matrix.of (TangentIntervals.derivative H a den) =
      ProjectedTensorBox.physical H w (numerators a) id den := by
  have hp : (inverseScale : ℝ) ≠ 0 := by norm_num [inverseScale]
  have hd : (den : ℝ) ≠ 0 := by exact_mod_cast hn
  ext i j
  simp only [Matrix.mul_apply, TangentDefect.leftMatrix, Matrix.of_apply,
    TangentIntervals.derivative, ProjectedTensorBox.physical, numerators, id_eq, Int.cast_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
  field_simp
  ring

/-- The exact first projected Gram jet acts by the certified matrix on the same input vector. -/
theorem action {n : ℕ} (H : Matrix (Fin 6) (Fin 6) ℂ) (w : Inverse)
    (a : Grid n) (den : ℤ) (hn : den ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    project (TangentDefect.leftMatrix w)
      (rowDerivative (centerProducts H) 0 (FirstOrderGram.horizontalDirection a den x)) =
      Matrix.toEuclideanLin (ProjectedTensorBox.physical H w (numerators a) id den) x := by
  rw [FirstOrderGram.action, ← matrix_eq H w a den hn]
  apply PiLp.ext
  intro i
  change (TangentDefect.leftMatrix w *ᵥ
     (Matrix.of (TangentIntervals.derivative H a den) *ᵥ (fun j => x j))) i =
    ((TangentDefect.leftMatrix w * Matrix.of (TangentIntervals.derivative H a den)) *ᵥ (fun j => x j)) i
  rw [Matrix.mulVec_mulVec]

#print axioms action
run_cmd do
  for ax in ← Lean.collectAxioms ``action do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.ProjectedFirst
