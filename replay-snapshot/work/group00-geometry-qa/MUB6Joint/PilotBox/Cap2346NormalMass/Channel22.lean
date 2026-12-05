import MUB6Joint.PilotBox.Cap2346NormalMass.ChannelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

private theorem block0 : ChannelBlock 22 0 = true := by decide +kernel
private theorem block1 : ChannelBlock 22 1 = true := by decide +kernel
private theorem block2 : ChannelBlock 22 2 = true := by decide +kernel
private theorem block3 : ChannelBlock 22 3 = true := by decide +kernel
private theorem block4 : ChannelBlock 22 4 = true := by decide +kernel
private theorem block5 : ChannelBlock 22 5 = true := by decide +kernel
private theorem block6 : ChannelBlock 22 6 = true := by decide +kernel
private theorem block7 : ChannelBlock 22 7 = true := by decide +kernel
private theorem block8 : ChannelBlock 22 8 = true := by decide +kernel
private theorem block9 : ChannelBlock 22 9 = true := by decide +kernel
private theorem block10 : ChannelBlock 22 10 = true := by decide +kernel
private theorem block11 : ChannelBlock 22 11 = true := by decide +kernel
private theorem block12 : ChannelBlock 22 12 = true := by decide +kernel
private theorem block13 : ChannelBlock 22 13 = true := by decide +kernel
private theorem block14 : ChannelBlock 22 14 = true := by decide +kernel
private theorem block15 : ChannelBlock 22 15 = true := by decide +kernel
private theorem block16 : ChannelBlock 22 16 = true := by decide +kernel
private theorem block17 : ChannelBlock 22 17 = true := by decide +kernel
private theorem block18 : ChannelBlock 22 18 = true := by decide +kernel
private theorem block19 : ChannelBlock 22 19 = true := by decide +kernel
private theorem block20 : ChannelBlock 22 20 = true := by decide +kernel
/-- All checked blocks in row 22 of the original coefficient table. -/
theorem channel22 : ∀ b : Fin 21, ChannelBlock 22 b = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, True.intro⟩

end MUB6Joint.PilotBox.Cap2346NormalMass
