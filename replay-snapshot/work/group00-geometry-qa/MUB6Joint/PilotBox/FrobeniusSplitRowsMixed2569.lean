import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569Part00
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569Part01
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569Part02
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569Part03
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569Part04
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569Part05
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569Part06
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569
open FrobeniusRowDataMixed2569

private theorem mass_eq : mass = 6725638105292691250208227304988319614362805189621932232779131732876650066305510285214781836462651753352027469566384273349018441949433105806039552 := by
  simp only [mass, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd]
  rw [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20] <;> decide +kernel

/-- Compare the integer norm numerator with the chosen rational cap. -/
theorem checked : mass * (32768 : Int)^2 ≤ (scale*608041)^2 := by
  rw [mass_eq] <;> decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2569
