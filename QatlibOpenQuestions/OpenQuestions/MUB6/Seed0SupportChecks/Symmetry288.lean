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

namespace Symmetry288

private theorem block288 : checkRange 288 checkSym 12 = true := by decide +kernel
private theorem block300 : checkRange 300 checkSym 12 = true := by decide +kernel
private theorem block312 : checkRange 312 checkSym 12 = true := by decide +kernel
private theorem block324 : checkRange 324 checkSym 12 = true := by decide +kernel
private theorem block336 : checkRange 336 checkSym 12 = true := by decide +kernel
private theorem block348 : checkRange 348 checkSym 12 = true := by decide +kernel
private theorem block360 : checkRange 360 checkSym 12 = true := by decide +kernel
private theorem block372 : checkRange 372 checkSym 12 = true := by decide +kernel
private theorem block384 : checkRange 384 checkSym 12 = true := by decide +kernel
private theorem block396 : checkRange 396 checkSym 12 = true := by decide +kernel
private theorem block408 : checkRange 408 checkSym 12 = true := by decide +kernel
private theorem block420 : checkRange 420 checkSym 12 = true := by decide +kernel
theorem verified : checkRange 288 checkSym 144 = true :=
  (checked_append 288 checkSym 72 72 (checked_append 288 checkSym 36 36 (checked_append 288 checkSym 12 24 block288 (checked_append 300 checkSym 12 12 block300 block312)) (checked_append 324 checkSym 12 24 block324 (checked_append 336 checkSym 12 12 block336 block348))) (checked_append 360 checkSym 36 36 (checked_append 360 checkSym 12 24 block360 (checked_append 372 checkSym 12 12 block372 block384)) (checked_append 396 checkSym 12 24 block396 (checked_append 408 checkSym 12 12 block408 block420))))
#print axioms verified
end Symmetry288
end QatlibOpenQuestions.MUB6.Seed0Support
