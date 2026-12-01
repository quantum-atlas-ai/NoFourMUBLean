module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraphLogic
import Lean.Util.CollectAxioms

/-! Neighborhood masks for a consecutive interval of real labels.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
namespace QatlibOpenQuestions.MUB6.Seed0Support.Covers720To741
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

private theorem part720 : checkRange 720 checkCover 8 = true := by decide +kernel
private theorem part728 : checkRange 728 checkCover 8 = true := by decide +kernel
private theorem part736 : checkRange 736 checkCover 5 = true := by decide +kernel
theorem verified : checkRange 720 checkCover 21 = true :=
  (checked_append 720 checkCover 8 13 part720 (checked_append 728 checkCover 8 5 part728 part736))
#print axioms verified
end QatlibOpenQuestions.MUB6.Seed0Support.Covers720To741
