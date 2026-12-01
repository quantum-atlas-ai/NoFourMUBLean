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

namespace Masks480

private theorem block480 : checkRange 480 checkMask 12 = true := by decide +kernel
private theorem block492 : checkRange 492 checkMask 12 = true := by decide +kernel
private theorem block504 : checkRange 504 checkMask 12 = true := by decide +kernel
private theorem block516 : checkRange 516 checkMask 12 = true := by decide +kernel
private theorem block528 : checkRange 528 checkMask 12 = true := by decide +kernel
private theorem block540 : checkRange 540 checkMask 12 = true := by decide +kernel
private theorem block552 : checkRange 552 checkMask 12 = true := by decide +kernel
private theorem block564 : checkRange 564 checkMask 12 = true := by decide +kernel
private theorem block576 : checkRange 576 checkMask 12 = true := by decide +kernel
private theorem block588 : checkRange 588 checkMask 12 = true := by decide +kernel
private theorem block600 : checkRange 600 checkMask 12 = true := by decide +kernel
private theorem block612 : checkRange 612 checkMask 12 = true := by decide +kernel
private theorem block624 : checkRange 624 checkMask 12 = true := by decide +kernel
private theorem block636 : checkRange 636 checkMask 12 = true := by decide +kernel
private theorem block648 : checkRange 648 checkMask 12 = true := by decide +kernel
private theorem block660 : checkRange 660 checkMask 12 = true := by decide +kernel
private theorem block672 : checkRange 672 checkMask 12 = true := by decide +kernel
private theorem block684 : checkRange 684 checkMask 12 = true := by decide +kernel
private theorem block696 : checkRange 696 checkMask 12 = true := by decide +kernel
private theorem block708 : checkRange 708 checkMask 12 = true := by decide +kernel
theorem verified : checkRange 480 checkMask 240 = true :=
  (checked_append 480 checkMask 120 120 (checked_append 480 checkMask 60 60 (checked_append 480 checkMask 24 36 (checked_append 480 checkMask 12 12 block480 block492) (checked_append 504 checkMask 12 24 block504 (checked_append 516 checkMask 12 12 block516 block528))) (checked_append 540 checkMask 24 36 (checked_append 540 checkMask 12 12 block540 block552) (checked_append 564 checkMask 12 24 block564 (checked_append 576 checkMask 12 12 block576 block588)))) (checked_append 600 checkMask 60 60 (checked_append 600 checkMask 24 36 (checked_append 600 checkMask 12 12 block600 block612) (checked_append 624 checkMask 12 24 block624 (checked_append 636 checkMask 12 12 block636 block648))) (checked_append 660 checkMask 24 36 (checked_append 660 checkMask 12 12 block660 block672) (checked_append 684 checkMask 12 24 block684 (checked_append 696 checkMask 12 12 block696 block708)))))
#print axioms verified
end Masks480
end QatlibOpenQuestions.MUB6.Seed0Support
