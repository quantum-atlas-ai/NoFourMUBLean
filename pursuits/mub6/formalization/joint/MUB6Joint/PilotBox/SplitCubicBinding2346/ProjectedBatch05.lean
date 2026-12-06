import MUB6Joint.PilotBox.SplitCubicBinding2346.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitCubicBinding2346
open MUB6Joint.PilotBox

theorem projected_row05 (j : Fin 64) : projectedMatch 5 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row06 (j : Fin 64) : projectedMatch 6 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row07 (j : Fin 64) : projectedMatch 7 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row08 (j : Fin 64) : projectedMatch 8 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem projected_row09 (j : Fin 64) : projectedMatch 9 j := by
  unfold projectedMatch
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel

end MUB6Joint.PilotBox.SplitCubicBinding2346
