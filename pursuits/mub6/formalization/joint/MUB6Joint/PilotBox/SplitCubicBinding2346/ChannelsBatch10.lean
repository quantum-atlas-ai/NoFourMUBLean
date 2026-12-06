import MUB6Joint.PilotBox.SplitCubicBinding2346.Data

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace MUB6Joint.PilotBox.SplitCubicBinding2346
open MUB6Joint.PilotBox

theorem channels_row10 (j : Fin 64) : channelMatch 10 j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem channels_row11 (j : Fin 64) : channelMatch 11 j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem channels_row12 (j : Fin 64) : channelMatch 12 j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem channels_row13 (j : Fin 64) : channelMatch 13 j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel


theorem channels_row14 (j : Fin 64) : channelMatch 14 j := by
  unfold channelMatch
  rw [packed_terms]
  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order 4 16).surjective j
  revert b
  fin_cases a <;> decide +kernel

end MUB6Joint.PilotBox.SplitCubicBinding2346
