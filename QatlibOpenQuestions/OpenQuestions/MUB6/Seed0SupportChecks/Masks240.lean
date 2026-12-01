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

namespace Masks240

private theorem block240 : checkRange 240 checkMask 12 = true := by decide +kernel
private theorem block252 : checkRange 252 checkMask 12 = true := by decide +kernel
private theorem block264 : checkRange 264 checkMask 12 = true := by decide +kernel
private theorem block276 : checkRange 276 checkMask 12 = true := by decide +kernel
private theorem block288 : checkRange 288 checkMask 12 = true := by decide +kernel
private theorem block300 : checkRange 300 checkMask 12 = true := by decide +kernel
private theorem block312 : checkRange 312 checkMask 12 = true := by decide +kernel
private theorem block324 : checkRange 324 checkMask 12 = true := by decide +kernel
private theorem block336 : checkRange 336 checkMask 12 = true := by decide +kernel
private theorem block348 : checkRange 348 checkMask 12 = true := by decide +kernel
private theorem block360 : checkRange 360 checkMask 12 = true := by decide +kernel
private theorem block372 : checkRange 372 checkMask 12 = true := by decide +kernel
private theorem block384 : checkRange 384 checkMask 12 = true := by decide +kernel
private theorem block396 : checkRange 396 checkMask 12 = true := by decide +kernel
private theorem block408 : checkRange 408 checkMask 12 = true := by decide +kernel
private theorem block420 : checkRange 420 checkMask 12 = true := by decide +kernel
private theorem block432 : checkRange 432 checkMask 12 = true := by decide +kernel
private theorem block444 : checkRange 444 checkMask 12 = true := by decide +kernel
private theorem block456 : checkRange 456 checkMask 12 = true := by decide +kernel
private theorem block468 : checkRange 468 checkMask 12 = true := by decide +kernel
theorem verified : checkRange 240 checkMask 240 = true :=
  (checked_append 240 checkMask 120 120 (checked_append 240 checkMask 60 60 (checked_append 240 checkMask 24 36 (checked_append 240 checkMask 12 12 block240 block252) (checked_append 264 checkMask 12 24 block264 (checked_append 276 checkMask 12 12 block276 block288))) (checked_append 300 checkMask 24 36 (checked_append 300 checkMask 12 12 block300 block312) (checked_append 324 checkMask 12 24 block324 (checked_append 336 checkMask 12 12 block336 block348)))) (checked_append 360 checkMask 60 60 (checked_append 360 checkMask 24 36 (checked_append 360 checkMask 12 12 block360 block372) (checked_append 384 checkMask 12 24 block384 (checked_append 396 checkMask 12 12 block396 block408))) (checked_append 420 checkMask 24 36 (checked_append 420 checkMask 12 12 block420 block432) (checked_append 444 checkMask 12 24 block444 (checked_append 456 checkMask 12 12 block456 block468)))))
#print axioms verified
end Masks240
end QatlibOpenQuestions.MUB6.Seed0Support
