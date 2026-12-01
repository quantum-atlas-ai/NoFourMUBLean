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

namespace Symmetry144

private theorem block144 : checkRange 144 checkSym 12 = true := by decide +kernel
private theorem block156 : checkRange 156 checkSym 12 = true := by decide +kernel
private theorem block168 : checkRange 168 checkSym 12 = true := by decide +kernel
private theorem block180 : checkRange 180 checkSym 12 = true := by decide +kernel
private theorem block192 : checkRange 192 checkSym 12 = true := by decide +kernel
private theorem block204 : checkRange 204 checkSym 12 = true := by decide +kernel
private theorem block216 : checkRange 216 checkSym 12 = true := by decide +kernel
private theorem block228 : checkRange 228 checkSym 12 = true := by decide +kernel
private theorem block240 : checkRange 240 checkSym 12 = true := by decide +kernel
private theorem block252 : checkRange 252 checkSym 12 = true := by decide +kernel
private theorem block264 : checkRange 264 checkSym 12 = true := by decide +kernel
private theorem block276 : checkRange 276 checkSym 12 = true := by decide +kernel
theorem verified : checkRange 144 checkSym 144 = true :=
  (checked_append 144 checkSym 72 72 (checked_append 144 checkSym 36 36 (checked_append 144 checkSym 12 24 block144 (checked_append 156 checkSym 12 12 block156 block168)) (checked_append 180 checkSym 12 24 block180 (checked_append 192 checkSym 12 12 block192 block204))) (checked_append 216 checkSym 36 36 (checked_append 216 checkSym 12 24 block216 (checked_append 228 checkSym 12 12 block228 block240)) (checked_append 252 checkSym 12 24 block252 (checked_append 264 checkSym 12 12 block264 block276))))
#print axioms verified
end Symmetry144
end QatlibOpenQuestions.MUB6.Seed0Support
