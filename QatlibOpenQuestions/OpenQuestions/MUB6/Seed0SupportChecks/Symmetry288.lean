module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross288To320
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross320To352
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross352To384
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross384To416
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross416To448

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Symmetry288

theorem verified : checkRange 288 checkSym 144 = true :=
  (checked_append 288 checkSym 64 80 (checked_append 288 checkSym 32 32 Cross288To320.verified Cross320To352.verified) (checked_append 352 checkSym 32 48 Cross352To384.verified (checked_append 384 checkSym 32 16 Cross384To416.verified (checked_subrange checkSym Cross416To448.verified 416 16 (by decide) (by decide)))))
#print axioms verified
end Symmetry288
end QatlibOpenQuestions.MUB6.Seed0Support
