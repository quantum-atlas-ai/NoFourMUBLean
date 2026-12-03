module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinedSuite.All24
import Lean.Util.CollectAxioms

/-! Exact domain sizes and the kernel axiom closure of the complete Tao M24 layer.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoRefined.Audit24

example : 32 * level24.parents = 775680 ∧ level24.profiles = 9611 := by decide +kernel
example : PhysicalClassification level24 := All24.physical

#print axioms All24.inputs
#print axioms All24.templates
#print axioms All24.physical
run_cmd do
  for target in #[``All24.inputs, ``All24.templates, ``All24.physical] do
    for axiomName in ← Lean.collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName}"

end QatlibOpenQuestions.MUB6.TaoRefined.Audit24
