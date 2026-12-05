import MUB6Joint.PilotBox.Cap2346NormalMass.ChannelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

private theorem block0 : ProjectBlock 19 0 = true := by decide +kernel
private theorem block1 : ProjectBlock 19 1 = true := by decide +kernel
private theorem block2 : ProjectBlock 19 2 = true := by decide +kernel
private theorem block3 : ProjectBlock 19 3 = true := by decide +kernel
private theorem block4 : ProjectBlock 19 4 = true := by decide +kernel
private theorem block5 : ProjectBlock 19 5 = true := by decide +kernel
private theorem block6 : ProjectBlock 19 6 = true := by decide +kernel
private theorem block7 : ProjectBlock 19 7 = true := by decide +kernel
private theorem block8 : ProjectBlock 19 8 = true := by decide +kernel
private theorem block9 : ProjectBlock 19 9 = true := by decide +kernel
private theorem block10 : ProjectBlock 19 10 = true := by decide +kernel
private theorem block11 : ProjectBlock 19 11 = true := by decide +kernel
private theorem block12 : ProjectBlock 19 12 = true := by decide +kernel
private theorem block13 : ProjectBlock 19 13 = true := by decide +kernel
private theorem block14 : ProjectBlock 19 14 = true := by decide +kernel
private theorem block15 : ProjectBlock 19 15 = true := by decide +kernel
private theorem block16 : ProjectBlock 19 16 = true := by decide +kernel
private theorem block17 : ProjectBlock 19 17 = true := by decide +kernel
private theorem block18 : ProjectBlock 19 18 = true := by decide +kernel
private theorem block19 : ProjectBlock 19 19 = true := by decide +kernel
private theorem block20 : ProjectBlock 19 20 = true := by decide +kernel
/-- All checked blocks in row 19 of the original coefficient table. -/
theorem projection19 : ∀ b : Fin 21, ProjectBlock 19 b = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, True.intro⟩

end MUB6Joint.PilotBox.Cap2346NormalMass
