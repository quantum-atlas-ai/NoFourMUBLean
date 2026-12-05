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
namespace QatlibOpenQuestions.MUB6.Seed0Support.Covers160To240
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

private theorem part160 : checkRange 160 checkCover 8 = true := by decide +kernel
private theorem part168 : checkRange 168 checkCover 8 = true := by decide +kernel
private theorem part176 : checkRange 176 checkCover 8 = true := by decide +kernel
private theorem part184 : checkRange 184 checkCover 8 = true := by decide +kernel
private theorem part192 : checkRange 192 checkCover 8 = true := by decide +kernel
private theorem part200 : checkRange 200 checkCover 8 = true := by decide +kernel
private theorem part208 : checkRange 208 checkCover 8 = true := by decide +kernel
private theorem part216 : checkRange 216 checkCover 8 = true := by decide +kernel
private theorem part224 : checkRange 224 checkCover 8 = true := by decide +kernel
private theorem part232 : checkRange 232 checkCover 8 = true := by decide +kernel
theorem verified : checkRange 160 checkCover 80 = true :=
  (checked_append 160 checkCover 40 40 (checked_append 160 checkCover 16 24 (checked_append 160 checkCover 8 8 part160 part168) (checked_append 176 checkCover 8 16 part176 (checked_append 184 checkCover 8 8 part184 part192))) (checked_append 200 checkCover 16 24 (checked_append 200 checkCover 8 8 part200 part208) (checked_append 216 checkCover 8 16 part216 (checked_append 224 checkCover 8 8 part224 part232))))
#print axioms verified
end QatlibOpenQuestions.MUB6.Seed0Support.Covers160To240
