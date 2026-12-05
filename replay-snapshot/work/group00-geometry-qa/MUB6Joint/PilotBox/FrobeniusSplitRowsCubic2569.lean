import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2569Part00
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2569Part01
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2569Part02
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2569Part03
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2569Part04
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2569Part05
import MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2569Part06
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2569
open FrobeniusRowDataCubic2569

private theorem mass_eq : mass = 3241239029854979276758184464989000390761134387886862832896345014633328916054049277441912860989544166801712908329334766537917247237632499034795855775707650519118094908913954498272615839200994560 := by
  simp only [mass, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil,
    Fin.val_succ, Fin.val_zero, Nat.reduceAdd]
  rw [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20] <;> decide +kernel

/-- Compare the integer norm numerator with the chosen rational cap. -/
theorem checked : mass * (32768 : Int)^2 ≤ (scale*9931601)^2 := by
  rw [mass_eq] <;> decide +kernel

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.FrobeniusSplitRowsCubic2569
