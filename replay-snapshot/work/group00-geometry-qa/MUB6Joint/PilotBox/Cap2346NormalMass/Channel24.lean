import MUB6Joint.PilotBox.Cap2346NormalMass.ChannelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

private theorem block0 : ChannelBlock 24 0 = true := by decide +kernel
private theorem block1 : ChannelBlock 24 1 = true := by decide +kernel
private theorem block2 : ChannelBlock 24 2 = true := by decide +kernel
private theorem block3 : ChannelBlock 24 3 = true := by decide +kernel
private theorem block4 : ChannelBlock 24 4 = true := by decide +kernel
private theorem block5 : ChannelBlock 24 5 = true := by decide +kernel
private theorem block6 : ChannelBlock 24 6 = true := by decide +kernel
private theorem block7 : ChannelBlock 24 7 = true := by decide +kernel
private theorem block8 : ChannelBlock 24 8 = true := by decide +kernel
private theorem block9 : ChannelBlock 24 9 = true := by decide +kernel
private theorem block10 : ChannelBlock 24 10 = true := by decide +kernel
private theorem block11 : ChannelBlock 24 11 = true := by decide +kernel
private theorem block12 : ChannelBlock 24 12 = true := by decide +kernel
private theorem block13 : ChannelBlock 24 13 = true := by decide +kernel
private theorem block14 : ChannelBlock 24 14 = true := by decide +kernel
private theorem block15 : ChannelBlock 24 15 = true := by decide +kernel
private theorem block16 : ChannelBlock 24 16 = true := by decide +kernel
private theorem block17 : ChannelBlock 24 17 = true := by decide +kernel
private theorem block18 : ChannelBlock 24 18 = true := by decide +kernel
private theorem block19 : ChannelBlock 24 19 = true := by decide +kernel
private theorem block20 : ChannelBlock 24 20 = true := by decide +kernel
/-- All checked blocks in row 24 of the original coefficient table. -/
theorem channel24 : ∀ b : Fin 21, ChannelBlock 24 b = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, True.intro⟩

end MUB6Joint.PilotBox.Cap2346NormalMass
