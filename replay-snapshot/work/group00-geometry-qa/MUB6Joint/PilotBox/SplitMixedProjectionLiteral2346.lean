import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row00
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row01
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row02
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row03
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row04
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row05
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row06
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row07
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row08
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row09
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row10
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row11
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row12
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row13
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row14
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row15
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row16
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row17
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row18
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row19
import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Columns.Row20
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346

private theorem allSlices (g : Fin 7) : ∀ i : Fin 21, SliceOK i g = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨Row00.checked g, Row01.checked g, Row02.checked g,
    Row03.checked g, Row04.checked g, Row05.checked g,
    Row06.checked g, Row07.checked g, Row08.checked g,
    Row09.checked g, Row10.checked g, Row11.checked g,
    Row12.checked g, Row13.checked g, Row14.checked g,
    Row15.checked g, Row16.checked g, Row17.checked g,
    Row18.checked g, Row19.checked g, Row20.checked g, True.intro⟩

/-- The original projected mixed interval has the exact released center and width in every entry. -/
theorem checked (i : Fin 21) (j : Fin 84) : Matches i j := by
  have hj := j.isLt
  let g : Fin 7 := ⟨j.val / 12, by omega⟩
  let s : Fin 12 := ⟨j.val % 12, Nat.mod_lt _ (by decide)⟩
  have equal : column g s = j := by
    apply Fin.ext
    exact Nat.div_add_mod j.val 12
  rw [← equal]
  exact checked_at (allSlices g i) s

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346
