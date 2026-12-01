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

namespace Masks1440

private theorem block1440 : checkRange 1440 checkMask 12 = true := by decide +kernel
private theorem block1452 : checkRange 1452 checkMask 12 = true := by decide +kernel
private theorem block1464 : checkRange 1464 checkMask 12 = true := by decide +kernel
private theorem block1476 : checkRange 1476 checkMask 12 = true := by decide +kernel
private theorem block1488 : checkRange 1488 checkMask 12 = true := by decide +kernel
private theorem block1500 : checkRange 1500 checkMask 12 = true := by decide +kernel
private theorem block1512 : checkRange 1512 checkMask 12 = true := by decide +kernel
private theorem block1524 : checkRange 1524 checkMask 12 = true := by decide +kernel
private theorem block1536 : checkRange 1536 checkMask 12 = true := by decide +kernel
private theorem block1548 : checkRange 1548 checkMask 12 = true := by decide +kernel
private theorem block1560 : checkRange 1560 checkMask 12 = true := by decide +kernel
private theorem block1572 : checkRange 1572 checkMask 11 = true := by decide +kernel
theorem verified : checkRange 1440 checkMask 143 = true :=
  (checked_append 1440 checkMask 72 71 (checked_append 1440 checkMask 36 36 (checked_append 1440 checkMask 12 24 block1440 (checked_append 1452 checkMask 12 12 block1452 block1464)) (checked_append 1476 checkMask 12 24 block1476 (checked_append 1488 checkMask 12 12 block1488 block1500))) (checked_append 1512 checkMask 36 35 (checked_append 1512 checkMask 12 24 block1512 (checked_append 1524 checkMask 12 12 block1524 block1536)) (checked_append 1548 checkMask 12 23 block1548 (checked_append 1560 checkMask 12 11 block1560 block1572))))
#print axioms verified
end Masks1440
end QatlibOpenQuestions.MUB6.Seed0Support
