import KernelAtlas.SC175Replay.LiteralParams
import KernelAtlas.X.SC175.T2Data
import KernelAtlas.Tangent2S
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.BoundLiteralParams
open Hadamard6 NoFourMUBs.StageC NoFourMUBs.KernelAtlas

/-- Scalar inequalities for the original SC175 tangent parameters. -/
theorem scalar_bounds :
    pq.E * (12 + pq.E) * cfg.Z ^ 2 ≤ (t2cfg.ke : ℚ) ∧
    pq.E * cfg.Z ≤ (t2cfg.eZ : ℚ) ∧ 0 < tq2.DT ∧ 0 ≤ tq2.rHbar ∧ 0 ≤ tq2.nbar := by
  change (((36963 : ℚ) / 549755813888) * (12+((36963 : ℚ) / 549755813888)) * (268435456:ℚ)^2 ≤ 58137772358) ∧
    (((36963 : ℚ) / 549755813888) * 268435456 ≤ 19) ∧ (0 < (6:ℚ)) ∧ (0 ≤ ((15312037181 : ℚ) / 549755813888)) ∧ (0 ≤ ((273535481 : ℚ) / 68719476736))
  exact AuditLiteral.scalar_bounds

/-- The published norm parameter is nonnegative. -/
theorem nonnegative_bar : 0 ≤ pq.Kbar := by
  change 0 ≤ ((1000000001 : ℚ) / 1000000000)
  exact AuditLiteral.nonnegative_bar


private theorem rat_abs_eq (a : ℚ) : Rat.abs a = |a| := by
  unfold Rat.abs
  split
  next nonnegative => exact (abs_of_nonneg nonnegative).symm
  next negative => exact (abs_of_neg (lt_of_not_ge negative)).symm

private def column (k : ℕ) : Bool :=
  allI6 fun i => decide (sum6Q (fun j => |(t2cfg.tc.Tp k j i : ℚ) - t2cfg.tc.OT|) ≤ tq2.tcol * tq2.DT)

private theorem col0 : column 0 = true := by
  change (decide (|(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(0:ℚ)-2| + |(4:ℚ)-2| + |(0:ℚ)-2| + |(4:ℚ)-2| + |(0:ℚ)-2| + |(4:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(0:ℚ)-2| + |(4:ℚ)-2| + |(0:ℚ)-2| + |(4:ℚ)-2| + |(0:ℚ)-2| + |(4:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ))) = true
  simpa only [rat_abs_eq] using AuditLiteral.col0

private theorem col1 : column 1 = true := by
  change (decide (|(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(0:ℚ)-2| + |(4:ℚ)-2| + |(0:ℚ)-2| + |(4:ℚ)-2| + |(0:ℚ)-2| + |(4:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| + |(3:ℚ)-2| + |(1:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(0:ℚ)-2| + |(4:ℚ)-2| + |(0:ℚ)-2| + |(4:ℚ)-2| + |(0:ℚ)-2| + |(4:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ))) = true
  simpa only [rat_abs_eq] using AuditLiteral.col1

private theorem col2 : column 2 = true := by
  change (decide (|(3:ℚ)-2| + |(0:ℚ)-2| + |(3:ℚ)-2| + |(3:ℚ)-2| + |(0:ℚ)-2| + |(3:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(1:ℚ)-2| + |(4:ℚ)-2| + |(1:ℚ)-2| + |(1:ℚ)-2| + |(4:ℚ)-2| + |(1:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(3:ℚ)-2| + |(0:ℚ)-2| + |(3:ℚ)-2| + |(3:ℚ)-2| + |(0:ℚ)-2| + |(3:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(1:ℚ)-2| + |(4:ℚ)-2| + |(1:ℚ)-2| + |(1:ℚ)-2| + |(4:ℚ)-2| + |(1:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(3:ℚ)-2| + |(0:ℚ)-2| + |(3:ℚ)-2| + |(3:ℚ)-2| + |(0:ℚ)-2| + |(3:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(1:ℚ)-2| + |(4:ℚ)-2| + |(1:ℚ)-2| + |(1:ℚ)-2| + |(4:ℚ)-2| + |(1:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ))) = true
  simpa only [rat_abs_eq] using AuditLiteral.col2

private theorem col3 : column 3 = true := by
  change (decide (|(3:ℚ)-2| + |(3:ℚ)-2| + |(0:ℚ)-2| + |(3:ℚ)-2| + |(3:ℚ)-2| + |(0:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(1:ℚ)-2| + |(1:ℚ)-2| + |(4:ℚ)-2| + |(1:ℚ)-2| + |(1:ℚ)-2| + |(4:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(3:ℚ)-2| + |(3:ℚ)-2| + |(0:ℚ)-2| + |(3:ℚ)-2| + |(3:ℚ)-2| + |(0:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(1:ℚ)-2| + |(1:ℚ)-2| + |(4:ℚ)-2| + |(1:ℚ)-2| + |(1:ℚ)-2| + |(4:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(3:ℚ)-2| + |(3:ℚ)-2| + |(0:ℚ)-2| + |(3:ℚ)-2| + |(3:ℚ)-2| + |(0:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ)) && decide (|(1:ℚ)-2| + |(1:ℚ)-2| + |(4:ℚ)-2| + |(1:ℚ)-2| + |(1:ℚ)-2| + |(4:ℚ)-2| ≤ (2 : ℚ)*(6:ℚ))) = true
  simpa only [rat_abs_eq] using AuditLiteral.col3


/-- The four published tangent columns satisfy the original row budgets. -/
theorem columns :
    (allNat 4 fun k => allI6 fun i =>
      decide (sum6Q (fun j => |(t2cfg.tc.Tp k j i : ℚ) - t2cfg.tc.OT|) ≤ tq2.tcol * tq2.DT)) = true := by
  change (column 3 && (column 2 && (column 1 && (column 0 && true)))) = true
  rw [col3, col2, col1, col0]


private theorem level0 : T2LevelOK cfg pq t2cfg tq2 0 := AuditLiteral.level0
private theorem level1 : T2LevelOK cfg pq t2cfg tq2 1 := AuditLiteral.level1
private theorem level2 : T2LevelOK cfg pq t2cfg tq2 2 := AuditLiteral.level2
private theorem level3 : T2LevelOK cfg pq t2cfg tq2 3 := AuditLiteral.level3

/-- Check the exact tangent parameters used by the published SC175 geometry. -/
theorem checked : T2ParOK cfg pq t2cfg tq2 :=
  ⟨scalar_bounds.1, scalar_bounds.2.1, scalar_bounds.2.2.1, scalar_bounds.2.2.2.1,
    scalar_bounds.2.2.2.2, columns, level0, level1, level2, level3⟩

#print axioms checked
run_cmd do
  for decl in [``checked] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.BoundLiteralParams
