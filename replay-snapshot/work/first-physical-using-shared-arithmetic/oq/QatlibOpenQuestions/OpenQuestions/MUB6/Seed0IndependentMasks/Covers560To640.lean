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
namespace QatlibOpenQuestions.MUB6.Seed0Support.Covers560To640
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

private theorem part560 : checkRange 560 checkCover 8 = true := by decide +kernel
private theorem part568 : checkRange 568 checkCover 8 = true := by decide +kernel
private theorem part576 : checkRange 576 checkCover 8 = true := by decide +kernel
private theorem part584 : checkRange 584 checkCover 8 = true := by decide +kernel
private theorem part592 : checkRange 592 checkCover 8 = true := by decide +kernel
private theorem part600 : checkRange 600 checkCover 8 = true := by decide +kernel
private theorem part608 : checkRange 608 checkCover 8 = true := by decide +kernel
private theorem part616 : checkRange 616 checkCover 8 = true := by decide +kernel
private theorem part624 : checkRange 624 checkCover 8 = true := by decide +kernel
private theorem part632 : checkRange 632 checkCover 8 = true := by decide +kernel
theorem verified : checkRange 560 checkCover 80 = true :=
  (checked_append 560 checkCover 40 40 (checked_append 560 checkCover 16 24 (checked_append 560 checkCover 8 8 part560 part568) (checked_append 576 checkCover 8 16 part576 (checked_append 584 checkCover 8 8 part584 part592))) (checked_append 600 checkCover 16 24 (checked_append 600 checkCover 8 8 part600 part608) (checked_append 616 checkCover 8 16 part616 (checked_append 624 checkCover 8 8 part624 part632))))
#print axioms verified
end QatlibOpenQuestions.MUB6.Seed0Support.Covers560To640
