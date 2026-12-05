import MUB6Joint.PilotBox.Cap2346NormalMass.ChannelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

private theorem block0 : ProjectBlock 12 0 = true := by decide +kernel
private theorem block1 : ProjectBlock 12 1 = true := by decide +kernel
private theorem block2 : ProjectBlock 12 2 = true := by decide +kernel
private theorem block3 : ProjectBlock 12 3 = true := by decide +kernel
private theorem block4 : ProjectBlock 12 4 = true := by decide +kernel
private theorem block5 : ProjectBlock 12 5 = true := by decide +kernel
private theorem block6 : ProjectBlock 12 6 = true := by decide +kernel
private theorem block7 : ProjectBlock 12 7 = true := by decide +kernel
private theorem block8 : ProjectBlock 12 8 = true := by decide +kernel
private theorem block9 : ProjectBlock 12 9 = true := by decide +kernel
private theorem block10 : ProjectBlock 12 10 = true := by decide +kernel
private theorem block11 : ProjectBlock 12 11 = true := by decide +kernel
private theorem block12 : ProjectBlock 12 12 = true := by decide +kernel
private theorem block13 : ProjectBlock 12 13 = true := by decide +kernel
private theorem block14 : ProjectBlock 12 14 = true := by decide +kernel
private theorem block15 : ProjectBlock 12 15 = true := by decide +kernel
private theorem block16 : ProjectBlock 12 16 = true := by decide +kernel
private theorem block17 : ProjectBlock 12 17 = true := by decide +kernel
private theorem block18 : ProjectBlock 12 18 = true := by decide +kernel
private theorem block19 : ProjectBlock 12 19 = true := by decide +kernel
private theorem block20 : ProjectBlock 12 20 = true := by decide +kernel
/-- All checked blocks in row 12 of the original coefficient table. -/
theorem projection12 : ∀ b : Fin 21, ProjectBlock 12 b = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, True.intro⟩

end MUB6Joint.PilotBox.Cap2346NormalMass
