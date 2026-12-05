import MUB6Joint.PilotBox.Cap2346NormalMass.ChannelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

private theorem block0 : ChannelBlock 15 0 = true := by decide +kernel
private theorem block1 : ChannelBlock 15 1 = true := by decide +kernel
private theorem block2 : ChannelBlock 15 2 = true := by decide +kernel
private theorem block3 : ChannelBlock 15 3 = true := by decide +kernel
private theorem block4 : ChannelBlock 15 4 = true := by decide +kernel
private theorem block5 : ChannelBlock 15 5 = true := by decide +kernel
private theorem block6 : ChannelBlock 15 6 = true := by decide +kernel
private theorem block7 : ChannelBlock 15 7 = true := by decide +kernel
private theorem block8 : ChannelBlock 15 8 = true := by decide +kernel
private theorem block9 : ChannelBlock 15 9 = true := by decide +kernel
private theorem block10 : ChannelBlock 15 10 = true := by decide +kernel
private theorem block11 : ChannelBlock 15 11 = true := by decide +kernel
private theorem block12 : ChannelBlock 15 12 = true := by decide +kernel
private theorem block13 : ChannelBlock 15 13 = true := by decide +kernel
private theorem block14 : ChannelBlock 15 14 = true := by decide +kernel
private theorem block15 : ChannelBlock 15 15 = true := by decide +kernel
private theorem block16 : ChannelBlock 15 16 = true := by decide +kernel
private theorem block17 : ChannelBlock 15 17 = true := by decide +kernel
private theorem block18 : ChannelBlock 15 18 = true := by decide +kernel
private theorem block19 : ChannelBlock 15 19 = true := by decide +kernel
private theorem block20 : ChannelBlock 15 20 = true := by decide +kernel
/-- All checked blocks in row 15 of the original coefficient table. -/
theorem channel15 : ∀ b : Fin 21, ChannelBlock 15 b = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, True.intro⟩

end MUB6Joint.PilotBox.Cap2346NormalMass
