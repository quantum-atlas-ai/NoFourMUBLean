import MUB6Joint.PilotBox.Cap2346NormalMass.ChannelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

private theorem block0 : ChannelBlock 28 0 = true := by decide +kernel
private theorem block1 : ChannelBlock 28 1 = true := by decide +kernel
private theorem block2 : ChannelBlock 28 2 = true := by decide +kernel
private theorem block3 : ChannelBlock 28 3 = true := by decide +kernel
private theorem block4 : ChannelBlock 28 4 = true := by decide +kernel
private theorem block5 : ChannelBlock 28 5 = true := by decide +kernel
private theorem block6 : ChannelBlock 28 6 = true := by decide +kernel
private theorem block7 : ChannelBlock 28 7 = true := by decide +kernel
private theorem block8 : ChannelBlock 28 8 = true := by decide +kernel
private theorem block9 : ChannelBlock 28 9 = true := by decide +kernel
private theorem block10 : ChannelBlock 28 10 = true := by decide +kernel
private theorem block11 : ChannelBlock 28 11 = true := by decide +kernel
private theorem block12 : ChannelBlock 28 12 = true := by decide +kernel
private theorem block13 : ChannelBlock 28 13 = true := by decide +kernel
private theorem block14 : ChannelBlock 28 14 = true := by decide +kernel
private theorem block15 : ChannelBlock 28 15 = true := by decide +kernel
private theorem block16 : ChannelBlock 28 16 = true := by decide +kernel
private theorem block17 : ChannelBlock 28 17 = true := by decide +kernel
private theorem block18 : ChannelBlock 28 18 = true := by decide +kernel
private theorem block19 : ChannelBlock 28 19 = true := by decide +kernel
private theorem block20 : ChannelBlock 28 20 = true := by decide +kernel
/-- All checked blocks in row 28 of the original coefficient table. -/
theorem channel28 : ∀ b : Fin 21, ChannelBlock 28 b = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, True.intro⟩

end MUB6Joint.PilotBox.Cap2346NormalMass
