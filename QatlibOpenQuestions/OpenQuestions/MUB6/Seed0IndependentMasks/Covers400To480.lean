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
namespace QatlibOpenQuestions.MUB6.Seed0Support.Covers400To480
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

private theorem part400 : checkRange 400 checkCover 8 = true := by decide +kernel
private theorem part408 : checkRange 408 checkCover 8 = true := by decide +kernel
private theorem part416 : checkRange 416 checkCover 8 = true := by decide +kernel
private theorem part424 : checkRange 424 checkCover 8 = true := by decide +kernel
private theorem part432 : checkRange 432 checkCover 8 = true := by decide +kernel
private theorem part440 : checkRange 440 checkCover 8 = true := by decide +kernel
private theorem part448 : checkRange 448 checkCover 8 = true := by decide +kernel
private theorem part456 : checkRange 456 checkCover 8 = true := by decide +kernel
private theorem part464 : checkRange 464 checkCover 8 = true := by decide +kernel
private theorem part472 : checkRange 472 checkCover 8 = true := by decide +kernel
theorem verified : checkRange 400 checkCover 80 = true :=
  (checked_append 400 checkCover 40 40 (checked_append 400 checkCover 16 24 (checked_append 400 checkCover 8 8 part400 part408) (checked_append 416 checkCover 8 16 part416 (checked_append 424 checkCover 8 8 part424 part432))) (checked_append 440 checkCover 16 24 (checked_append 440 checkCover 8 8 part440 part448) (checked_append 456 checkCover 8 16 part456 (checked_append 464 checkCover 8 8 part464 part472))))
#print axioms verified
end QatlibOpenQuestions.MUB6.Seed0Support.Covers400To480
