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

namespace Symmetry432

private theorem block432 : checkRange 432 checkSym 12 = true := by decide +kernel
private theorem block444 : checkRange 444 checkSym 12 = true := by decide +kernel
private theorem block456 : checkRange 456 checkSym 12 = true := by decide +kernel
private theorem block468 : checkRange 468 checkSym 12 = true := by decide +kernel
private theorem block480 : checkRange 480 checkSym 12 = true := by decide +kernel
private theorem block492 : checkRange 492 checkSym 12 = true := by decide +kernel
private theorem block504 : checkRange 504 checkSym 12 = true := by decide +kernel
private theorem block516 : checkRange 516 checkSym 12 = true := by decide +kernel
private theorem block528 : checkRange 528 checkSym 12 = true := by decide +kernel
private theorem block540 : checkRange 540 checkSym 12 = true := by decide +kernel
private theorem block552 : checkRange 552 checkSym 12 = true := by decide +kernel
private theorem block564 : checkRange 564 checkSym 12 = true := by decide +kernel
theorem verified : checkRange 432 checkSym 144 = true :=
  (checked_append 432 checkSym 72 72 (checked_append 432 checkSym 36 36 (checked_append 432 checkSym 12 24 block432 (checked_append 444 checkSym 12 12 block444 block456)) (checked_append 468 checkSym 12 24 block468 (checked_append 480 checkSym 12 12 block480 block492))) (checked_append 504 checkSym 36 36 (checked_append 504 checkSym 12 24 block504 (checked_append 516 checkSym 12 12 block516 block528)) (checked_append 540 checkSym 12 24 block540 (checked_append 552 checkSym 12 12 block552 block564))))
#print axioms verified
end Symmetry432
end QatlibOpenQuestions.MUB6.Seed0Support
