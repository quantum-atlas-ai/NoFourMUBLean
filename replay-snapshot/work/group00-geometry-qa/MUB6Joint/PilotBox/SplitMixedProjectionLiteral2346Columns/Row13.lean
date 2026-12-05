import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346ColumnsData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346.Row13

private theorem block0 : SliceOK 13 0 = true := by decide +kernel
private theorem block1 : SliceOK 13 1 = true := by decide +kernel
private theorem block2 : SliceOK 13 2 = true := by decide +kernel
private theorem block3 : SliceOK 13 3 = true := by decide +kernel
private theorem block4 : SliceOK 13 4 = true := by decide +kernel
private theorem block5 : SliceOK 13 5 = true := by decide +kernel
private theorem block6 : SliceOK 13 6 = true := by decide +kernel

/-- The seven checked slices cover every original entry in output row 13. -/
theorem checked : ∀ g : Fin 7, SliceOK 13 g = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨block0, block1, block2, block3, block4, block5, block6, True.intro⟩

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346.Row13
