import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row0Block0
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row0Block1
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row0Block2
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row0Block3
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row1Block0
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row1Block1
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row1Block2
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row1Block3
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row2Block0
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row2Block1
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row2Block2
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row2Block3
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row3Block0
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row3Block1
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row3Block2
import MUB6Joint.PilotBox.Cap2346WeightedQuartic.Row3Block3
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.Cap2346WeightedQuartic
open scoped BigOperators

open Cap2346Output (normalData normal_output)
open CornerOutputMatrix (action)
open FrobeniusRowDataQuartic2346 (columns)

private theorem block_exact (i : Fin 4) (b : Fin 16) : blockMass i b = masses i b := by
  fin_cases i
  · fin_cases b
    · exact mass0_0
    · exact mass0_1
    · exact mass0_2
    · exact mass0_3
    · exact mass0_4
    · exact mass0_5
    · exact mass0_6
    · exact mass0_7
    · exact mass0_8
    · exact mass0_9
    · exact mass0_10
    · exact mass0_11
    · exact mass0_12
    · exact mass0_13
    · exact mass0_14
    · exact mass0_15
  · fin_cases b
    · exact mass1_0
    · exact mass1_1
    · exact mass1_2
    · exact mass1_3
    · exact mass1_4
    · exact mass1_5
    · exact mass1_6
    · exact mass1_7
    · exact mass1_8
    · exact mass1_9
    · exact mass1_10
    · exact mass1_11
    · exact mass1_12
    · exact mass1_13
    · exact mass1_14
    · exact mass1_15
  · fin_cases b
    · exact mass2_0
    · exact mass2_1
    · exact mass2_2
    · exact mass2_3
    · exact mass2_4
    · exact mass2_5
    · exact mass2_6
    · exact mass2_7
    · exact mass2_8
    · exact mass2_9
    · exact mass2_10
    · exact mass2_11
    · exact mass2_12
    · exact mass2_13
    · exact mass2_14
    · exact mass2_15
  · fin_cases b
    · exact mass3_0
    · exact mass3_1
    · exact mass3_2
    · exact mass3_3
    · exact mass3_4
    · exact mass3_5
    · exact mass3_6
    · exact mass3_7
    · exact mass3_8
    · exact mass3_9
    · exact mass3_10
    · exact mass3_11
    · exact mass3_12
    · exact mass3_13
    · exact mass3_14
    · exact mass3_15

/-- The exact rational Frobenius budget of the weighted original interval. -/
theorem mass_bound : ((∑ i, ∑ j, (weightedEntry i j)^2 : ℤ) : ℚ) /
    ((outputScale * scale : ℤ) : ℚ)^2 ≤ (16434 : ℚ)^2 := by
  have split (i : Fin 4) : (∑ j, (weightedEntry i j)^2) = ∑ b, masses i b := by
    calc
      (∑ j : Fin columns, (weightedEntry i j)^2) =
          ∑ p : Fin 16 × Fin 16, (weightedEntry i (MixedTensor.order 16 16 p))^2 :=
        ((MixedTensor.order 16 16).sum_comp (fun j : Fin (16*16) => (weightedEntry i j)^2)).symm
      _ = ∑ b : Fin 16, blockMass i b := by
        rw [Fintype.sum_prod_type]
        rfl
      _ = ∑ b, masses i b := Finset.sum_congr rfl fun b _ => block_exact i b
  simp_rw [split]
  decide +kernel

/-- The real weighted derivative bound for any tensor in the original interval. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin columns) ℝ)
    (inside : ∀ i j, |a i j - (midpoint i j : ℝ)/(scale : ℝ)| ≤ (width i j : ℝ)/(scale : ℝ))
    (v : EuclideanSpace ℝ (Fin columns)) : ‖action normal_output (action a v)‖ ≤ 16434 * ‖v‖ := by
  rw [CornerOutputMatrix.action_mul]
  exact WeightedBox.norm_le normalData a midpoint width outputScale scale
    (by decide +kernel) (by decide +kernel) inside 16434 (by decide +kernel) mass_bound v

#print axioms operator_bound
run_cmd do
  for decl in #[``mass_bound, ``operator_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346WeightedQuartic
