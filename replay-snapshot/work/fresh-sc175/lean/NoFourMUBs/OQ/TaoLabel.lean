import NoFourMUBs.StageC.Basic
import NoFourMUBs.OQ.TaoLabelRadius
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Exact Tao radii joined to the published continuous same-label inner-product theorem. -/

set_option autoImplicit false
set_option warningAsError true

namespace NoFourMUBs.OQ

/-- Two flat vectors in one of the 155 certified-radius labels cannot be orthogonal. -/
theorem tao_same_label_not_orthogonal (l : Fin 155) {v : Hadamard6.I6 → ℝ}
    {w w' : Hadamard6.I6 → ℂ}
    (hw : StageC.InLabel v (Qatlib.MUB.TaoGraph.actualLabelRadius l) w)
    (hw' : StageC.InLabel v (Qatlib.MUB.TaoGraph.actualLabelRadius l) w') :
    StageC.ip w w' ≠ 0 := by
  have hp := StageC.norm_ip_gt_of_inLabel (Qatlib.MUB.TaoGraph.actualLabelRadius_lt_tenth l) hw hw'
  intro hzero
  rw [hzero, norm_zero] at hp
  exact (not_lt_of_ge (Real.sqrt_nonneg 6)) hp

open Lean in
run_cmd do
  for axiomName in ← collectAxioms ``tao_same_label_not_orthogonal do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
      throwError "tao_same_label_not_orthogonal depends on {axiomName}"

end NoFourMUBs.OQ
