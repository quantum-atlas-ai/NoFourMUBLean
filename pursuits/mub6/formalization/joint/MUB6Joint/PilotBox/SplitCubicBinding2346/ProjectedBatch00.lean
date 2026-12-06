import MUB6Joint.PilotBox.SplitCubicBinding2346.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitCubicBinding2346
open MUB6Joint.PilotBox

theorem projected_row00 (j : Fin 64) : projectedMatch 0 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row01 (j : Fin 64) : projectedMatch 1 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row02 (j : Fin 64) : projectedMatch 2 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row03 (j : Fin 64) : projectedMatch 3 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row04 (j : Fin 64) : projectedMatch 4 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel

end MUB6Joint.PilotBox.SplitCubicBinding2346
