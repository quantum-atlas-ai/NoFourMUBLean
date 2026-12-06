import MUB6Joint.PilotBox.Cap2346WeightedMixed.Row0Block0
import MUB6Joint.PilotBox.Cap2346WeightedMixed.Row1Block0
import MUB6Joint.PilotBox.Cap2346WeightedMixed.Row2Block0
import MUB6Joint.PilotBox.Cap2346WeightedMixed.Row3Block0
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedMixed
open scoped BigOperators

open Cap2346Output (normalData normal_output)
open CornerOutputMatrix (action)
open FrobeniusRowDataMixed2346 (columns)

private theorem block_exact (i : Fin 4) (b : Fin 4) : blockMass i b = masses i b := by
  fin_cases i
  · fin_cases b
    · exact mass0_0
    · exact mass0_1
    · exact mass0_2
    · exact mass0_3
  · fin_cases b
    · exact mass1_0
    · exact mass1_1
    · exact mass1_2
    · exact mass1_3
  · fin_cases b
    · exact mass2_0
    · exact mass2_1
    · exact mass2_2
    · exact mass2_3
  · fin_cases b
    · exact mass3_0
    · exact mass3_1
    · exact mass3_2
    · exact mass3_3

/-- The exact rational Frobenius budget of the weighted original interval. -/
theorem mass_bound : ((∑ i, ∑ j, (weightedEntry i j)^2 : ℤ) : ℚ) /
    ((outputScale * scale : ℤ) : ℚ)^2 ≤ (1180 : ℚ)^2 := by
  have split (i : Fin 4) : (∑ j, (weightedEntry i j)^2) = ∑ b, masses i b := by
    calc
      (∑ j : Fin columns, (weightedEntry i j)^2) =
          ∑ p : Fin 4 × Fin 21, (weightedEntry i (MixedTensor.order 4 21 p))^2 :=
        ((MixedTensor.order 4 21).sum_comp (fun j : Fin (4*21) => (weightedEntry i j)^2)).symm
      _ = ∑ b : Fin 4, blockMass i b := by
        rw [Fintype.sum_prod_type]
        rfl
      _ = ∑ b, masses i b := Finset.sum_congr rfl fun b _ => block_exact i b
  simp_rw [split]
  decide +kernel

/-- The real weighted derivative bound for any tensor in the original interval. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin columns) ℝ)
    (inside : ∀ i j, |a i j - (midpoint i j : ℝ)/(scale : ℝ)| ≤ (width i j : ℝ)/(scale : ℝ))
    (v : EuclideanSpace ℝ (Fin columns)) : ‖action normal_output (action a v)‖ ≤ 1180 * ‖v‖ := by
  rw [CornerOutputMatrix.action_mul]
  exact WeightedBox.norm_le normalData a midpoint width outputScale scale
    (by decide +kernel) (by decide +kernel) inside 1180 (by decide +kernel) mass_bound v

#print axioms operator_bound
run_cmd do
  for decl in #[``mass_bound, ``operator_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346WeightedMixed
