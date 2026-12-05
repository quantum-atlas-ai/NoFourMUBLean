import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2346Part00
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2346Part01
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2346Part02
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2346Part03
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2346Part04
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2346Part05
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2346Part06
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2346
open FrobeniusRowDataQuartic2346

private theorem mass_eq : mass = 24650097790912308911862868727307922519677928775555241658652708327976632298803557491808891821423246121884252923343452881114487998353578480823998358875274058397856464833730959601759206416318151354240853967205131699651627729611376326888420308992 := by
  simp only [mass, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd]
  rw [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20] <;> decide +kernel

/-- Compare the integer norm numerator with the chosen rational cap. -/
theorem checked : mass * (32768 : Int)^2 ≤ (scale*10069105)^2 := by
  rw [mass_eq] <;> decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2346
