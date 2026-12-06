import MUB6Joint.PilotBox.SplitCubicBinding2346.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitCubicBinding2346
open MUB6Joint.PilotBox

theorem projected_row15 (j : Fin 64) : projectedMatch 15 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row16 (j : Fin 64) : projectedMatch 16 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row17 (j : Fin 64) : projectedMatch 17 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row18 (j : Fin 64) : projectedMatch 18 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row19 (j : Fin 64) : projectedMatch 19 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel

end MUB6Joint.PilotBox.SplitCubicBinding2346
