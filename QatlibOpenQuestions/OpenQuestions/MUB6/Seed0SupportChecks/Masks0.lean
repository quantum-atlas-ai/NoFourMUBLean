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

namespace Masks0

private theorem block0 : checkRange 0 checkMask 12 = true := by decide +kernel
private theorem block12 : checkRange 12 checkMask 12 = true := by decide +kernel
private theorem block24 : checkRange 24 checkMask 12 = true := by decide +kernel
private theorem block36 : checkRange 36 checkMask 12 = true := by decide +kernel
private theorem block48 : checkRange 48 checkMask 12 = true := by decide +kernel
private theorem block60 : checkRange 60 checkMask 12 = true := by decide +kernel
private theorem block72 : checkRange 72 checkMask 12 = true := by decide +kernel
private theorem block84 : checkRange 84 checkMask 12 = true := by decide +kernel
private theorem block96 : checkRange 96 checkMask 12 = true := by decide +kernel
private theorem block108 : checkRange 108 checkMask 12 = true := by decide +kernel
private theorem block120 : checkRange 120 checkMask 12 = true := by decide +kernel
private theorem block132 : checkRange 132 checkMask 12 = true := by decide +kernel
private theorem block144 : checkRange 144 checkMask 12 = true := by decide +kernel
private theorem block156 : checkRange 156 checkMask 12 = true := by decide +kernel
private theorem block168 : checkRange 168 checkMask 12 = true := by decide +kernel
private theorem block180 : checkRange 180 checkMask 12 = true := by decide +kernel
private theorem block192 : checkRange 192 checkMask 12 = true := by decide +kernel
private theorem block204 : checkRange 204 checkMask 12 = true := by decide +kernel
private theorem block216 : checkRange 216 checkMask 12 = true := by decide +kernel
private theorem block228 : checkRange 228 checkMask 12 = true := by decide +kernel
theorem verified : checkRange 0 checkMask 240 = true :=
  (checked_append 0 checkMask 120 120 (checked_append 0 checkMask 60 60 (checked_append 0 checkMask 24 36 (checked_append 0 checkMask 12 12 block0 block12) (checked_append 24 checkMask 12 24 block24 (checked_append 36 checkMask 12 12 block36 block48))) (checked_append 60 checkMask 24 36 (checked_append 60 checkMask 12 12 block60 block72) (checked_append 84 checkMask 12 24 block84 (checked_append 96 checkMask 12 12 block96 block108)))) (checked_append 120 checkMask 60 60 (checked_append 120 checkMask 24 36 (checked_append 120 checkMask 12 12 block120 block132) (checked_append 144 checkMask 12 24 block144 (checked_append 156 checkMask 12 12 block156 block168))) (checked_append 180 checkMask 24 36 (checked_append 180 checkMask 12 12 block180 block192) (checked_append 204 checkMask 12 24 block204 (checked_append 216 checkMask 12 12 block216 block228)))))
#print axioms verified
end Masks0
end QatlibOpenQuestions.MUB6.Seed0Support
