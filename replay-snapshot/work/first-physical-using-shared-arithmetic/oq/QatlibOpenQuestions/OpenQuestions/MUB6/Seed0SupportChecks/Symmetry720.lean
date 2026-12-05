module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross704To736
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross736To741

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Symmetry720

theorem verified : checkRange 720 checkSym 21 = true :=
  (checked_append 720 checkSym 16 5 (checked_subrange checkSym Cross704To736.verified 720 16 (by decide) (by decide)) Cross736To741.verified)
#print axioms verified
end Symmetry720
end QatlibOpenQuestions.MUB6.Seed0Support
