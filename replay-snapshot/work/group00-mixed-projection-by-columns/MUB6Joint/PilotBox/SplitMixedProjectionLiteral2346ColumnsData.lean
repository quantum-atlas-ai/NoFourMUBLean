import MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346Data
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 32000

namespace MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346


private instance (i : Fin 21) (j : Fin 84) : Decidable (Matches i j) := by
  unfold Matches
  infer_instance

/-- The original column in one of the seven equal checked slices. -/
def column (g : Fin 7) (j : Fin 12) : Fin 84 :=
  ⟨12 * g.val + j.val, by have hg := g.isLt; have hj := j.isLt; omega⟩

/-- Exact reduction on one output row and twelve original projection columns. -/
def SliceOK (i : Fin 21) (g : Fin 7) : Bool :=
  (List.ofFn fun j : Fin 12 => j).all fun j => decide (Matches i (column g j))

/-- A successfully checked slice supplies the corresponding original entry equality. -/
theorem checked_at {i : Fin 21} {g : Fin 7} (h : SliceOK i g = true) (j : Fin 12) :
    Matches i (column g j) := by
  exact of_decide_eq_true ((List.all_eq_true.mp h) j (List.mem_ofFn.mpr ⟨j, rfl⟩))

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346
