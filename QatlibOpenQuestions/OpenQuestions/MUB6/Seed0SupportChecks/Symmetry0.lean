module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross0To32
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross32To64
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross64To96
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross96To128
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross128To160

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Symmetry0

theorem verified : checkRange 0 checkSym 144 = true :=
  (checked_append 0 checkSym 64 80 (checked_append 0 checkSym 32 32 Cross0To32.verified Cross32To64.verified) (checked_append 64 checkSym 32 48 Cross64To96.verified (checked_append 96 checkSym 32 16 Cross96To128.verified (checked_subrange checkSym Cross128To160.verified 128 16 (by decide) (by decide)))))
#print axioms verified
end Symmetry0
end QatlibOpenQuestions.MUB6.Seed0Support
