import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2346Part00
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2346Part01
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2346Part02
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2346Part03
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2346Part04
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2346Part05
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2346Part06
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2346
open FrobeniusRowDataCubic2346

private theorem mass_eq : mass = 1451505693450321642797076535112228335449656073261736911012597847922888059694002123317174358417697245208299284611544352524009451781218312626556315248273040173918420862591027999318684137223954249620480 := by
  simp only [mass, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd]
  rw [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20] <;> decide +kernel

/-- Compare the integer norm numerator with the chosen rational cap. -/
theorem checked : mass * (16384 : Int)^2 ≤ (scale*6490425)^2 := by
  rw [mass_eq] <;> decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2346
