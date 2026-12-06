import MUB6Joint.PilotBox.SplitCubicBinding2346.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitCubicBinding2346
open MUB6Joint.PilotBox

theorem channels_row20 (j : Fin 64) : channelMatch 20 j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem channels_row21 (j : Fin 64) : channelMatch 21 j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem channels_row22 (j : Fin 64) : channelMatch 22 j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem channels_row23 (j : Fin 64) : channelMatch 23 j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem channels_row24 (j : Fin 64) : channelMatch 24 j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel

end MUB6Joint.PilotBox.SplitCubicBinding2346
