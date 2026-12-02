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
namespace QatlibOpenQuestions.MUB6.Seed0Support.Covers80To160
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

private theorem part80 : checkRange 80 checkCover 8 = true := by decide +kernel
private theorem part88 : checkRange 88 checkCover 8 = true := by decide +kernel
private theorem part96 : checkRange 96 checkCover 8 = true := by decide +kernel
private theorem part104 : checkRange 104 checkCover 8 = true := by decide +kernel
private theorem part112 : checkRange 112 checkCover 8 = true := by decide +kernel
private theorem part120 : checkRange 120 checkCover 8 = true := by decide +kernel
private theorem part128 : checkRange 128 checkCover 8 = true := by decide +kernel
private theorem part136 : checkRange 136 checkCover 8 = true := by decide +kernel
private theorem part144 : checkRange 144 checkCover 8 = true := by decide +kernel
private theorem part152 : checkRange 152 checkCover 8 = true := by decide +kernel
theorem verified : checkRange 80 checkCover 80 = true :=
  (checked_append 80 checkCover 40 40 (checked_append 80 checkCover 16 24 (checked_append 80 checkCover 8 8 part80 part88) (checked_append 96 checkCover 8 16 part96 (checked_append 104 checkCover 8 8 part104 part112))) (checked_append 120 checkCover 16 24 (checked_append 120 checkCover 8 8 part120 part128) (checked_append 136 checkCover 8 16 part136 (checked_append 144 checkCover 8 8 part144 part152))))
#print axioms verified
end QatlibOpenQuestions.MUB6.Seed0Support.Covers80To160
