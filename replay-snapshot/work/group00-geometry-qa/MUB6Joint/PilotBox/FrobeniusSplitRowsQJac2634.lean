import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import MUB6Joint.PilotBox.FrobeniusSplitRowsQJac2634Part00
import MUB6Joint.PilotBox.FrobeniusSplitRowsQJac2634Part01
import MUB6Joint.PilotBox.FrobeniusSplitRowsQJac2634Part02
import MUB6Joint.PilotBox.FrobeniusSplitRowsQJac2634Part03
import MUB6Joint.PilotBox.FrobeniusSplitRowsQJac2634Part04
import MUB6Joint.PilotBox.FrobeniusSplitRowsQJac2634Part05
import MUB6Joint.PilotBox.FrobeniusSplitRowsQJac2634Part06
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsQJac2634
open FrobeniusRowDataQJac2634

private theorem mass_eq : mass = 90121319873215372863656790305389729535238245272566370225776461471143059045670086126927383689950589582138466722661635588803752187250902033398882378171982367729027174150132770678455535552 := by
  simp only [mass, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd]
  rw [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20] <;> decide +kernel

/-- Compare the integer norm numerator with the chosen rational cap. -/
theorem checked : mass * (8192 : Int)^2 ≤ (scale*1695811)^2 := by
  rw [mass_eq] <;> decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusSplitRowsQJac2634
