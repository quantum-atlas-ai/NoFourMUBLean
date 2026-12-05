import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2634Part00
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2634Part01
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2634Part02
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2634Part03
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2634Part04
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2634Part05
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2634Part06
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2634
open FrobeniusRowDataQuartic2634

private theorem mass_eq : mass = 124818357836133404198492881465022658473491114572823483700623787634363451068113593014148500822239823762768264084908974668292414322490223626254581241574706557602196707767208516355186001520621429946465237911595348457902226685752320 := by
  simp only [mass, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd]
  rw [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20] <;> decide +kernel

/-- Compare the integer norm numerator with the chosen rational cap. -/
theorem checked : mass * (65536 : Int)^2 ≤ (scale*24042005)^2 := by
  rw [mass_eq] <;> decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2634
