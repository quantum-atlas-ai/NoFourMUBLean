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
namespace QatlibOpenQuestions.MUB6.Seed0Support.Covers240To320
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

private theorem part240 : checkRange 240 checkCover 8 = true := by decide +kernel
private theorem part248 : checkRange 248 checkCover 8 = true := by decide +kernel
private theorem part256 : checkRange 256 checkCover 8 = true := by decide +kernel
private theorem part264 : checkRange 264 checkCover 8 = true := by decide +kernel
private theorem part272 : checkRange 272 checkCover 8 = true := by decide +kernel
private theorem part280 : checkRange 280 checkCover 8 = true := by decide +kernel
private theorem part288 : checkRange 288 checkCover 8 = true := by decide +kernel
private theorem part296 : checkRange 296 checkCover 8 = true := by decide +kernel
private theorem part304 : checkRange 304 checkCover 8 = true := by decide +kernel
private theorem part312 : checkRange 312 checkCover 8 = true := by decide +kernel
theorem verified : checkRange 240 checkCover 80 = true :=
  (checked_append 240 checkCover 40 40 (checked_append 240 checkCover 16 24 (checked_append 240 checkCover 8 8 part240 part248) (checked_append 256 checkCover 8 16 part256 (checked_append 264 checkCover 8 8 part264 part272))) (checked_append 280 checkCover 16 24 (checked_append 280 checkCover 8 8 part280 part288) (checked_append 296 checkCover 8 16 part296 (checked_append 304 checkCover 8 8 part304 part312))))
#print axioms verified
end QatlibOpenQuestions.MUB6.Seed0Support.Covers240To320
