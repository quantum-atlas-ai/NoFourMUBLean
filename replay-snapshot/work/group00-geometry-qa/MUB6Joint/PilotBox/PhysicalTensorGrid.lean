import MUB6Joint.PilotBox.PhysicalTensorMap
import MUB6Joint.PilotBox.FirstOrderGram

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PhysicalTensorGrid
open TangentArithmetic PhysicalTensorMap ProjectedTensorBox
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (delta)
open StoredJacobian (rows rowIndex)
open FirstOrderGram (phaseColumns horizontalDirection)

/-- Read the integer row difference in each phase-chart column. -/
def grid {n : ℕ} (a : Grid n) : Products n := rowDifference a

/-- Applying the integer grid reads the actual phase difference in the Gram row. -/
theorem evaluation {n : ℕ} (a : Grid n) (den : ℤ) (x : EuclideanSpace ℝ (Fin n))
    (p : Fin 30) (k : Fin 6) :
    evaluate (grid a) den x p k = delta (horizontalDirection a den x) (rowIndex p) k := by
  change (∑ j, (rowDifference a p k j : ℝ) / (den : ℝ) * x j) =
    PublishedProjection.rowLinear (rowIndex p) k (∑ j, x j • phaseColumns a den j)
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  let ij := rows (rowIndex p)
  change (((a ij.1 k j - a ij.2 k j : ℤ) : ℝ) / (den : ℝ)) * x j =
    x j * ((a ij.1 k j : ℝ) / (den : ℝ) - (a ij.2 k j : ℝ) / (den : ℝ))
  rw [Int.cast_sub, sub_div, mul_comm]

/-- The threefold product is the product of the corresponding physical row differences. -/
theorem cubic {n m l : ℕ} (a : Grid n) (b : Grid m) (c : Grid l) (da db dc : ℤ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin l)) (p : Fin 30) (k : Fin 6) :
    evaluate (mul (mul (grid a) (grid b)) (grid c)) ((da*db)*dc)
      (MixedTensor.dyad (MixedTensor.dyad x y) z) p k =
    delta (horizontalDirection a da x) (rowIndex p) k *
      delta (horizontalDirection b db y) (rowIndex p) k *
        delta (horizontalDirection c dc z) (rowIndex p) k := by
  rw [mul_evaluate, mul_evaluate, evaluation, evaluation, evaluation]

/-- The fourfold product uses the same row differences and the same ordered tensor convention. -/
theorem quartic {n m l o : ℕ} (a : Grid n) (b : Grid m) (c : Grid l) (d : Grid o)
    (da db dc dd : ℤ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin l)) (w : EuclideanSpace ℝ (Fin o)) (p : Fin 30) (k : Fin 6) :
    evaluate (mul (mul (mul (grid a) (grid b)) (grid c)) (grid d)) (((da*db)*dc)*dd)
      (MixedTensor.dyad (MixedTensor.dyad (MixedTensor.dyad x y) z) w) p k =
    delta (horizontalDirection a da x) (rowIndex p) k *
      delta (horizontalDirection b db y) (rowIndex p) k *
        delta (horizontalDirection c dc z) (rowIndex p) k *
          delta (horizontalDirection d dd w) (rowIndex p) k := by
  rw [mul_evaluate, cubic, evaluation]

#print axioms quartic
run_cmd do
  for decl in [``evaluation, ``cubic, ``quartic] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PhysicalTensorGrid
