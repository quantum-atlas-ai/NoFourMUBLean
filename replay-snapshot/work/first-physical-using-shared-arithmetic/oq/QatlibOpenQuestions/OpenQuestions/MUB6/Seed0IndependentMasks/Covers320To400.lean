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
namespace QatlibOpenQuestions.MUB6.Seed0Support.Covers320To400
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

private theorem part320 : checkRange 320 checkCover 8 = true := by decide +kernel
private theorem part328 : checkRange 328 checkCover 8 = true := by decide +kernel
private theorem part336 : checkRange 336 checkCover 8 = true := by decide +kernel
private theorem part344 : checkRange 344 checkCover 8 = true := by decide +kernel
private theorem part352 : checkRange 352 checkCover 8 = true := by decide +kernel
private theorem part360 : checkRange 360 checkCover 8 = true := by decide +kernel
private theorem part368 : checkRange 368 checkCover 8 = true := by decide +kernel
private theorem part376 : checkRange 376 checkCover 8 = true := by decide +kernel
private theorem part384 : checkRange 384 checkCover 8 = true := by decide +kernel
private theorem part392 : checkRange 392 checkCover 8 = true := by decide +kernel
theorem verified : checkRange 320 checkCover 80 = true :=
  (checked_append 320 checkCover 40 40 (checked_append 320 checkCover 16 24 (checked_append 320 checkCover 8 8 part320 part328) (checked_append 336 checkCover 8 16 part336 (checked_append 344 checkCover 8 8 part344 part352))) (checked_append 360 checkCover 16 24 (checked_append 360 checkCover 8 8 part360 part368) (checked_append 376 checkCover 8 16 part376 (checked_append 384 checkCover 8 8 part384 part392))))
#print axioms verified
end QatlibOpenQuestions.MUB6.Seed0Support.Covers320To400
