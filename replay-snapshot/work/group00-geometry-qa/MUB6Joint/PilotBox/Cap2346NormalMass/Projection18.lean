import MUB6Joint.PilotBox.Cap2346NormalMass.ChannelData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

private theorem block0 : ProjectBlock 18 0 = true := by decide +kernel
private theorem block1 : ProjectBlock 18 1 = true := by decide +kernel
private theorem block2 : ProjectBlock 18 2 = true := by decide +kernel
private theorem block3 : ProjectBlock 18 3 = true := by decide +kernel
private theorem block4 : ProjectBlock 18 4 = true := by decide +kernel
private theorem block5 : ProjectBlock 18 5 = true := by decide +kernel
private theorem block6 : ProjectBlock 18 6 = true := by decide +kernel
private theorem block7 : ProjectBlock 18 7 = true := by decide +kernel
private theorem block8 : ProjectBlock 18 8 = true := by decide +kernel
private theorem block9 : ProjectBlock 18 9 = true := by decide +kernel
private theorem block10 : ProjectBlock 18 10 = true := by decide +kernel
private theorem block11 : ProjectBlock 18 11 = true := by decide +kernel
private theorem block12 : ProjectBlock 18 12 = true := by decide +kernel
private theorem block13 : ProjectBlock 18 13 = true := by decide +kernel
private theorem block14 : ProjectBlock 18 14 = true := by decide +kernel
private theorem block15 : ProjectBlock 18 15 = true := by decide +kernel
private theorem block16 : ProjectBlock 18 16 = true := by decide +kernel
private theorem block17 : ProjectBlock 18 17 = true := by decide +kernel
private theorem block18 : ProjectBlock 18 18 = true := by decide +kernel
private theorem block19 : ProjectBlock 18 19 = true := by decide +kernel
private theorem block20 : ProjectBlock 18 20 = true := by decide +kernel
/-- All checked blocks in row 18 of the original coefficient table. -/
theorem projection18 : ∀ b : Fin 21, ProjectBlock 18 b = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, True.intro⟩

end MUB6Joint.PilotBox.Cap2346NormalMass
