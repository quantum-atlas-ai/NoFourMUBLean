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
namespace QatlibOpenQuestions.MUB6.Seed0Support.Covers640To720
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

private theorem part640 : checkRange 640 checkCover 8 = true := by decide +kernel
private theorem part648 : checkRange 648 checkCover 8 = true := by decide +kernel
private theorem part656 : checkRange 656 checkCover 8 = true := by decide +kernel
private theorem part664 : checkRange 664 checkCover 8 = true := by decide +kernel
private theorem part672 : checkRange 672 checkCover 8 = true := by decide +kernel
private theorem part680 : checkRange 680 checkCover 8 = true := by decide +kernel
private theorem part688 : checkRange 688 checkCover 8 = true := by decide +kernel
private theorem part696 : checkRange 696 checkCover 8 = true := by decide +kernel
private theorem part704 : checkRange 704 checkCover 8 = true := by decide +kernel
private theorem part712 : checkRange 712 checkCover 8 = true := by decide +kernel
theorem verified : checkRange 640 checkCover 80 = true :=
  (checked_append 640 checkCover 40 40 (checked_append 640 checkCover 16 24 (checked_append 640 checkCover 8 8 part640 part648) (checked_append 656 checkCover 8 16 part656 (checked_append 664 checkCover 8 8 part664 part672))) (checked_append 680 checkCover 16 24 (checked_append 680 checkCover 8 8 part680 part688) (checked_append 696 checkCover 8 16 part696 (checked_append 704 checkCover 8 8 part704 part712))))
#print axioms verified
end QatlibOpenQuestions.MUB6.Seed0Support.Covers640To720
