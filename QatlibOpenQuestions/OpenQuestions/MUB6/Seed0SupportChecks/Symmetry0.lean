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

namespace Symmetry0

private theorem block0 : checkRange 0 checkSym 12 = true := by decide +kernel
private theorem block12 : checkRange 12 checkSym 12 = true := by decide +kernel
private theorem block24 : checkRange 24 checkSym 12 = true := by decide +kernel
private theorem block36 : checkRange 36 checkSym 12 = true := by decide +kernel
private theorem block48 : checkRange 48 checkSym 12 = true := by decide +kernel
private theorem block60 : checkRange 60 checkSym 12 = true := by decide +kernel
private theorem block72 : checkRange 72 checkSym 12 = true := by decide +kernel
private theorem block84 : checkRange 84 checkSym 12 = true := by decide +kernel
private theorem block96 : checkRange 96 checkSym 12 = true := by decide +kernel
private theorem block108 : checkRange 108 checkSym 12 = true := by decide +kernel
private theorem block120 : checkRange 120 checkSym 12 = true := by decide +kernel
private theorem block132 : checkRange 132 checkSym 12 = true := by decide +kernel
theorem verified : checkRange 0 checkSym 144 = true :=
  (checked_append 0 checkSym 72 72 (checked_append 0 checkSym 36 36 (checked_append 0 checkSym 12 24 block0 (checked_append 12 checkSym 12 12 block12 block24)) (checked_append 36 checkSym 12 24 block36 (checked_append 48 checkSym 12 12 block48 block60))) (checked_append 72 checkSym 36 36 (checked_append 72 checkSym 12 24 block72 (checked_append 84 checkSym 12 12 block84 block96)) (checked_append 108 checkSym 12 24 block108 (checked_append 120 checkSym 12 12 block120 block132))))
#print axioms verified
end Symmetry0
end QatlibOpenQuestions.MUB6.Seed0Support
