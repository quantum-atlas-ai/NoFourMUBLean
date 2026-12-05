import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2569Part00
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2569Part01
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2569Part02
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2569Part03
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2569Part04
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2569Part05
import MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2569Part06
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2569
open FrobeniusRowDataQuartic2569

private theorem mass_eq : mass = 858941297527814100789204367023786509419060490867694020176551272850046121263241683684516685562564573477336491169340629104867753357343061457522617309569694130466499536349936571834371259797899732891185461789336739871391076739819053413632 := by
  simp only [mass, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd]
  rw [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20] <;> decide +kernel

/-- Compare the integer norm numerator with the chosen rational cap. -/
theorem checked : mass * (65536 : Int)^2 ≤ (scale*15397607)^2 := by
  rw [mass_eq] <;> decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusSplitRowsQuartic2569
