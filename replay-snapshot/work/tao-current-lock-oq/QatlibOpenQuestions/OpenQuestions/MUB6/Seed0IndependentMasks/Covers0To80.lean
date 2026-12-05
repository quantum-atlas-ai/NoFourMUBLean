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
namespace QatlibOpenQuestions.MUB6.Seed0Support.Covers0To80
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

private theorem part0 : checkRange 0 checkCover 8 = true := by decide +kernel
private theorem part8 : checkRange 8 checkCover 8 = true := by decide +kernel
private theorem part16 : checkRange 16 checkCover 8 = true := by decide +kernel
private theorem part24 : checkRange 24 checkCover 8 = true := by decide +kernel
private theorem part32 : checkRange 32 checkCover 8 = true := by decide +kernel
private theorem part40 : checkRange 40 checkCover 8 = true := by decide +kernel
private theorem part48 : checkRange 48 checkCover 8 = true := by decide +kernel
private theorem part56 : checkRange 56 checkCover 8 = true := by decide +kernel
private theorem part64 : checkRange 64 checkCover 8 = true := by decide +kernel
private theorem part72 : checkRange 72 checkCover 8 = true := by decide +kernel
theorem verified : checkRange 0 checkCover 80 = true :=
  (checked_append 0 checkCover 40 40 (checked_append 0 checkCover 16 24 (checked_append 0 checkCover 8 8 part0 part8) (checked_append 16 checkCover 8 16 part16 (checked_append 24 checkCover 8 8 part24 part32))) (checked_append 40 checkCover 16 24 (checked_append 40 checkCover 8 8 part40 part48) (checked_append 56 checkCover 8 16 part56 (checked_append 64 checkCover 8 8 part64 part72))))
#print axioms verified
end QatlibOpenQuestions.MUB6.Seed0Support.Covers0To80
