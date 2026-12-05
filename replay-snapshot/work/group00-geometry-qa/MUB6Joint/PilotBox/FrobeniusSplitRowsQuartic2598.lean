import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2598Part00
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2598Part01
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2598Part02
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2598Part03
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2598Part04
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2598Part05
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2598Part06
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2598
open FrobeniusRowDataQuartic2598

private theorem mass_eq : mass = 133806237761650208619540783475707132875421898751499927738149683646701160449554553343829746019533018152616394178938959274301967973740676550040312637179918876679979336464384672377565872631082004172095722906979455321048945853952 := by
  simp only [mass, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd]
  rw [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20] <;> decide +kernel

/-- Compare the integer norm numerator with the chosen rational cap. -/
theorem checked : mass * (1024 : Int)^2 ≤ (scale*196793)^2 := by
  rw [mass_eq] <;> decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2598
