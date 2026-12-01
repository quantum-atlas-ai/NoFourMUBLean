module

import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12FullPhysical
import Lean.Util.CollectAxioms

/-! Strict use of the full physical alternative for every actual surviving-parent M=12 child.
oq_supports: mub6
-/

set_option autoImplicit false
set_option warningAsError true

open QatlibOpenQuestions.MUB6
open QatlibOpenQuestions.MUB6.TaoM12

example (n : Fin 248832) (h : survivingParent n.val = true) :
    (∃ k : Fin 24240, retainedId k = n.val) ∨ ∃ c : Fin 6,
      TaoBoxes.Excluded (fun i => TaoBoxes.middle 12 (inputDigit n.val i) -
        (sourceExponent c i : ℝ)/3) (1/(2*(12 : ℝ))) :=
  all_originals_physical n h

#print axioms all_originals_physical

run_cmd do
  for a in ← Lean.collectAxioms ``all_originals_physical do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "unexpected axiom: {a}"
