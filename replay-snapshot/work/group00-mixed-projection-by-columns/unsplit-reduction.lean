import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Rows00
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Rows01
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Rows02
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Rows03
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Rows04
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Rows05
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Rows06
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346

private theorem checked_rows : ∀ i : Fin 21, rowOK i = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, True.intro⟩

/-- In every original column the released center and outward radius are preserved exactly. -/
theorem checked (i : Fin 21) (j : Fin 84) : Matches i j := by
  have h := checked_rows i
  unfold rowOK at h
  exact of_decide_eq_true ((List.all_eq_true.mp h) j (List.mem_ofFn.mpr ⟨j, rfl⟩))

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346
