import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598Part00
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598Part01
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598Part02
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598Part03
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598Part04
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598Part05
import MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598Part06
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
open FrobeniusRowDataMixed2598

private theorem mass_eq : mass = 21448018167876089480597321003650405971266289576881399243112301788543887591231463484723171638574111281294420285108992012927268135152750905553040 := by
  simp only [mass, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd]
  rw [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20] <;> decide +kernel

/-- Compare the integer norm numerator with the chosen rational cap. -/
theorem checked : mass * (65536 : Int)^2 ≤ (scale*1098777)^2 := by
  rw [mass_eq] <;> decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusSplitRowsMixed2598
