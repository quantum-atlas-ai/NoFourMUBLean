import MUB6Joint.PilotBox.PhysicalTensorChannel
import MUB6Joint.PilotBox.MixedTensor
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PhysicalTensorMap
open Matrix TangentArithmetic ProjectedTensorBox
open QatlibOpenQuestions.MUB6.SeedAtlas
open ExactCenterGram (pack weighted)
open HigherJets (project)
open StoredJacobian (P rowIndex)
open PhysicalTensorChannel (products sample sign)

/-- Apply the real tensor entries at their exact integer scale. -/
noncomputable def evaluate {n : ℕ} (a : Products n) (den : ℤ)
    (x : EuclideanSpace ℝ (Fin n)) (p : Fin 30) (k : Fin 6) : ℝ :=
  ∑ j, ((a p k j:ℤ):ℝ)/(den:ℝ) * x j

/-- Product of two arrays of row differences in the published tensor order. -/
def mul {m n : ℕ} (a : Products m) (b : Products n) : Products (m*n) :=
  fun p k index =>
    let ij := (MixedTensor.order m n).symm index
    a p k ij.1 * b p k ij.2

/-- An ordered product matrix acts on tensor directions by multiplying the two row evaluations. -/
theorem mul_evaluate {m n : ℕ} (a : Products m) (b : Products n) (da db : ℤ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) (p : Fin 30) (k : Fin 6) :
    evaluate (mul a b) (da*db) (MixedTensor.dyad x y) p k =
      evaluate a da x p k * evaluate b db y p k := by
  unfold evaluate
  rw [← (MixedTensor.order m n).sum_comp (fun j => ((mul a b p k j:ℤ):ℝ)/((da*db:ℤ):ℝ) *
    MixedTensor.dyad x y j), Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul, Equiv.symm_apply_apply, MixedTensor.dyad_order, Int.cast_mul, ← div_mul_div_comm]
  ring

/-- The real signs depend only on the order of the physical derivative. -/
def signed {n : ℕ} (e : Fin 4) (a : Products n) : Products n :=
  fun p k j => sign e p * a p k j

private theorem reorder {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℝ) :
    (∑ p, ∑ k, ∑ j, f j p k) = ∑ j, ∑ p, ∑ k, f j p k := by
  calc
    _ = ∑ p, ∑ j, ∑ k, f j p k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Transfer an exact product evaluation to the corresponding projected complex Gram row. -/
theorem projection {n : ℕ} (H : Matrix (Fin 6) (Fin 6) ℂ) (B : Inverse) (e : Fin 4)
    (a : Products n) (den : ℤ) (positive : 0 < den) (x : EuclideanSpace ℝ (Fin n))
    (g : P → Fin 6 → ℝ)
    (ticket : ∀ p k, evaluate a den x p k = g (rowIndex p) k) :
    project (TangentDefect.leftMatrix B)
      (fun i => ∑ k, (Complex.I^e.val * products H i k) * (g i k:ℂ)) =
      Matrix.toEuclideanLin (physical H B (signed e a) (sample e) den) x := by
  have nden : (den:ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  have nscale : (inverseScale:ℝ) ≠ 0 := by norm_num [inverseScale]
  apply PiLp.ext
  intro out
  change (∑ p, (TangentDefect.leftMatrix B out p) *
      pack (fun i => ∑ k, (Complex.I^e.val * products H i k) * (g i k:ℂ)) p) =
    ∑ j, physical H B (signed e a) (sample e) den out j * x j
  simp only [PhysicalTensorChannel.packed, ← ticket, evaluate, Finset.sum_mul, Finset.mul_sum]
  rw [reorder]
  simp only [physical, Matrix.of_apply, signed, Int.cast_mul, TangentDefect.leftMatrix, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
  field_simp
  ring

#print axioms projection
run_cmd do
  for ax in ← Lean.collectAxioms ``projection do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PhysicalTensorMap
