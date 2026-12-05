import MUB6Joint.PilotBox.Cap2346NormalMass.Row0Block0
import MUB6Joint.PilotBox.Cap2346NormalMass.Row0Block1
import MUB6Joint.PilotBox.Cap2346NormalMass.Row0Block2
import MUB6Joint.PilotBox.Cap2346NormalMass.Row0Block3
import MUB6Joint.PilotBox.Cap2346NormalMass.Row0Block4
import MUB6Joint.PilotBox.Cap2346NormalMass.Row0Block5
import MUB6Joint.PilotBox.Cap2346NormalMass.Row0Block6
import MUB6Joint.PilotBox.Cap2346NormalMass.Row1Block0
import MUB6Joint.PilotBox.Cap2346NormalMass.Row1Block1
import MUB6Joint.PilotBox.Cap2346NormalMass.Row1Block2
import MUB6Joint.PilotBox.Cap2346NormalMass.Row1Block3
import MUB6Joint.PilotBox.Cap2346NormalMass.Row1Block4
import MUB6Joint.PilotBox.Cap2346NormalMass.Row1Block5
import MUB6Joint.PilotBox.Cap2346NormalMass.Row1Block6
import MUB6Joint.PilotBox.Cap2346NormalMass.Row2Block0
import MUB6Joint.PilotBox.Cap2346NormalMass.Row2Block1
import MUB6Joint.PilotBox.Cap2346NormalMass.Row2Block2
import MUB6Joint.PilotBox.Cap2346NormalMass.Row2Block3
import MUB6Joint.PilotBox.Cap2346NormalMass.Row2Block4
import MUB6Joint.PilotBox.Cap2346NormalMass.Row2Block5
import MUB6Joint.PilotBox.Cap2346NormalMass.Row2Block6
import MUB6Joint.PilotBox.Cap2346NormalMass.Row3Block0
import MUB6Joint.PilotBox.Cap2346NormalMass.Row3Block1
import MUB6Joint.PilotBox.Cap2346NormalMass.Row3Block2
import MUB6Joint.PilotBox.Cap2346NormalMass.Row3Block3
import MUB6Joint.PilotBox.Cap2346NormalMass.Row3Block4
import MUB6Joint.PilotBox.Cap2346NormalMass.Row3Block5
import MUB6Joint.PilotBox.Cap2346NormalMass.Row3Block6
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

open Cap2346Output (normalData normal_output)
open CornerOutputMatrix (action)

private theorem block_exact (i : Fin 4) (b : Fin 21) : blockMass i b = masses i b := by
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
    · exact mass0_16
    · exact mass0_17
    · exact mass0_18
    · exact mass0_19
    · exact mass0_20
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
    · exact mass1_16
    · exact mass1_17
    · exact mass1_18
    · exact mass1_19
    · exact mass1_20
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
    · exact mass2_16
    · exact mass2_17
    · exact mass2_18
    · exact mass2_19
    · exact mass2_20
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
    · exact mass3_16
    · exact mass3_17
    · exact mass3_18
    · exact mass3_19
    · exact mass3_20

/-- Weighted Frobenius bound for the exact outward normal Hessian coefficients. -/
theorem mass_bound :
    ((∑ i, ∑ j, (weightedEntry i j)^2 : ℤ) : ℚ) /
      ((outputScale * scale : ℤ) : ℚ)^2 ≤ (2200 : ℚ)^2 := by
  have split (i : Fin 4) : (∑ j, (weightedEntry i j)^2) = ∑ b, masses i b := by
    rw [← (MixedTensor.order 21 21).sum_comp (fun j => (weightedEntry i j)^2),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun b _ => block_exact i b
  simp_rw [split]
  decide +kernel

/-- The normalized target readout sends any tensor in the original box into its checked budget. -/
theorem operator_bound (a : Matrix (Fin 21) (Fin (21*21)) ℝ)
    (inside : ∀ i j, |a i j - (midpoint i j : ℝ) / (scale : ℝ)| ≤
      (width i j : ℝ) / (scale : ℝ)) (v : EuclideanSpace ℝ (Fin (21*21))) :
    ‖action normal_output (action a v)‖ ≤ 2200 * ‖v‖ := by
  rw [CornerOutputMatrix.action_mul]
  exact WeightedBox.norm_le normalData a midpoint width outputScale scale
    (by decide +kernel) (by decide +kernel) inside 2200 (by decide +kernel) mass_bound v

#print axioms operator_bound
run_cmd do
  for decl in #[``mass_bound, ``operator_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346NormalMass
