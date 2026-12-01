module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraphLogic

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Symmetry576

private theorem block576 : checkRange 576 checkSym 12 = true := by decide +kernel
private theorem block588 : checkRange 588 checkSym 12 = true := by decide +kernel
private theorem block600 : checkRange 600 checkSym 12 = true := by decide +kernel
private theorem block612 : checkRange 612 checkSym 12 = true := by decide +kernel
private theorem block624 : checkRange 624 checkSym 12 = true := by decide +kernel
private theorem block636 : checkRange 636 checkSym 12 = true := by decide +kernel
private theorem block648 : checkRange 648 checkSym 12 = true := by decide +kernel
private theorem block660 : checkRange 660 checkSym 12 = true := by decide +kernel
private theorem block672 : checkRange 672 checkSym 12 = true := by decide +kernel
private theorem block684 : checkRange 684 checkSym 12 = true := by decide +kernel
private theorem block696 : checkRange 696 checkSym 12 = true := by decide +kernel
private theorem block708 : checkRange 708 checkSym 12 = true := by decide +kernel
theorem verified : checkRange 576 checkSym 144 = true :=
  (checked_append 576 checkSym 72 72 (checked_append 576 checkSym 36 36 (checked_append 576 checkSym 12 24 block576 (checked_append 588 checkSym 12 12 block588 block600)) (checked_append 612 checkSym 12 24 block612 (checked_append 624 checkSym 12 12 block624 block636))) (checked_append 648 checkSym 36 36 (checked_append 648 checkSym 12 24 block648 (checked_append 660 checkSym 12 12 block660 block672)) (checked_append 684 checkSym 12 24 block684 (checked_append 696 checkSym 12 12 block696 block708))))
#print axioms verified
end Symmetry576
end QatlibOpenQuestions.MUB6.Seed0Support
