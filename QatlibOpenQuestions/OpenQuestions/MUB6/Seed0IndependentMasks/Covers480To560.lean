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
namespace QatlibOpenQuestions.MUB6.Seed0Support.Covers480To560
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

private theorem part480 : checkRange 480 checkCover 8 = true := by decide +kernel
private theorem part488 : checkRange 488 checkCover 8 = true := by decide +kernel
private theorem part496 : checkRange 496 checkCover 8 = true := by decide +kernel
private theorem part504 : checkRange 504 checkCover 8 = true := by decide +kernel
private theorem part512 : checkRange 512 checkCover 8 = true := by decide +kernel
private theorem part520 : checkRange 520 checkCover 8 = true := by decide +kernel
private theorem part528 : checkRange 528 checkCover 8 = true := by decide +kernel
private theorem part536 : checkRange 536 checkCover 8 = true := by decide +kernel
private theorem part544 : checkRange 544 checkCover 8 = true := by decide +kernel
private theorem part552 : checkRange 552 checkCover 8 = true := by decide +kernel
theorem verified : checkRange 480 checkCover 80 = true :=
  (checked_append 480 checkCover 40 40 (checked_append 480 checkCover 16 24 (checked_append 480 checkCover 8 8 part480 part488) (checked_append 496 checkCover 8 16 part496 (checked_append 504 checkCover 8 8 part504 part512))) (checked_append 520 checkCover 16 24 (checked_append 520 checkCover 8 8 part520 part528) (checked_append 536 checkCover 8 16 part536 (checked_append 544 checkCover 8 8 part544 part552))))
#print axioms verified
end QatlibOpenQuestions.MUB6.Seed0Support.Covers480To560
