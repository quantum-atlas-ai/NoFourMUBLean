module

import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12OriginalPilot
import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12PhysicalProfiles
import Lean.Util.CollectAxioms

/-! # Physical consumers for all first 1,024 actual original M=12 source boxes. -/

set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoM12

theorem first1024_physical (n : Fin 1024) (hp : survivingParent n.val = true) :
    (∃ k : Fin 24240, retainedId k = n.val) ∨ ∃ c : Fin 6,
      TaoBoxes.Excluded (fun i => TaoBoxes.middle 12 (inputDigit n.val i) - (sourceExponent c i : ℝ)/3)
        (1/(2*(12 : ℝ))) :=
  physical_of_classification (Range0to1024.classified n.val (Nat.zero_le _) n.isLt hp)

run_cmd do
  for n in [``profileAgrees, ``original_physical, ``first1024_physical] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom: {ax}"

end QatlibOpenQuestions.MUB6.TaoM12
