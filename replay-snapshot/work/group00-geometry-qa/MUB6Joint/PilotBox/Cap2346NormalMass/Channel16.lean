import MUB6Joint.PilotBox.Cap2346NormalMass.ChannelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

private theorem block0 : ChannelBlock 16 0 = true := by decide +kernel
private theorem block1 : ChannelBlock 16 1 = true := by decide +kernel
private theorem block2 : ChannelBlock 16 2 = true := by decide +kernel
private theorem block3 : ChannelBlock 16 3 = true := by decide +kernel
private theorem block4 : ChannelBlock 16 4 = true := by decide +kernel
private theorem block5 : ChannelBlock 16 5 = true := by decide +kernel
private theorem block6 : ChannelBlock 16 6 = true := by decide +kernel
private theorem block7 : ChannelBlock 16 7 = true := by decide +kernel
private theorem block8 : ChannelBlock 16 8 = true := by decide +kernel
private theorem block9 : ChannelBlock 16 9 = true := by decide +kernel
private theorem block10 : ChannelBlock 16 10 = true := by decide +kernel
private theorem block11 : ChannelBlock 16 11 = true := by decide +kernel
private theorem block12 : ChannelBlock 16 12 = true := by decide +kernel
private theorem block13 : ChannelBlock 16 13 = true := by decide +kernel
private theorem block14 : ChannelBlock 16 14 = true := by decide +kernel
private theorem block15 : ChannelBlock 16 15 = true := by decide +kernel
private theorem block16 : ChannelBlock 16 16 = true := by decide +kernel
private theorem block17 : ChannelBlock 16 17 = true := by decide +kernel
private theorem block18 : ChannelBlock 16 18 = true := by decide +kernel
private theorem block19 : ChannelBlock 16 19 = true := by decide +kernel
private theorem block20 : ChannelBlock 16 20 = true := by decide +kernel
/-- All checked blocks in row 16 of the original coefficient table. -/
theorem channel16 : ∀ b : Fin 21, ChannelBlock 16 b = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, True.intro⟩

end MUB6Joint.PilotBox.Cap2346NormalMass
