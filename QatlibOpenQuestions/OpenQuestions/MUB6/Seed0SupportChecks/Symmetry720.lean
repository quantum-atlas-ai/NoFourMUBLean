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

namespace Symmetry720

private theorem block720 : checkRange 720 checkSym 12 = true := by decide +kernel
private theorem block732 : checkRange 732 checkSym 9 = true := by decide +kernel
theorem verified : checkRange 720 checkSym 21 = true :=
  (checked_append 720 checkSym 12 9 block720 block732)
#print axioms verified
end Symmetry720
end QatlibOpenQuestions.MUB6.Seed0Support
