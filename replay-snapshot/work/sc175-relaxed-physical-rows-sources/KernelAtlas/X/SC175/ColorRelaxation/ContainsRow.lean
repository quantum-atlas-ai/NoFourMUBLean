import KernelAtlas.X.SC175.RowValues
import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

/-- The relaxed rows retain every surviving bit of the released graph. -/
noncomputable def containsRow (i : Nat) : Bool :=
  ((oR2 i ||| orth i) == orth i) && ((uR2 i ||| cross i) == cross i)

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
