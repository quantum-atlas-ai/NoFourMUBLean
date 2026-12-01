module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross416To448
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross448To480
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross480To512
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross512To544
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross544To576

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Symmetry432

theorem verified : checkRange 432 checkSym 144 = true :=
  (checked_append 432 checkSym 48 96 (checked_append 432 checkSym 16 32 (checked_subrange checkSym Cross416To448.verified 432 16 (by decide) (by decide)) Cross448To480.verified) (checked_append 480 checkSym 32 64 Cross480To512.verified (checked_append 512 checkSym 32 32 Cross512To544.verified Cross544To576.verified)))
#print axioms verified
end Symmetry432
end QatlibOpenQuestions.MUB6.Seed0Support
