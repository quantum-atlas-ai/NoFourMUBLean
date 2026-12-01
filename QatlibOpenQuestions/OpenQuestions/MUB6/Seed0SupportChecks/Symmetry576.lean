module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross576To608
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross608To640
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross640To672
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross672To704
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross704To736

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Symmetry576

theorem verified : checkRange 576 checkSym 144 = true :=
  (checked_append 576 checkSym 64 80 (checked_append 576 checkSym 32 32 Cross576To608.verified Cross608To640.verified) (checked_append 640 checkSym 32 48 Cross640To672.verified (checked_append 672 checkSym 32 16 Cross672To704.verified (checked_subrange checkSym Cross704To736.verified 704 16 (by decide) (by decide)))))
#print axioms verified
end Symmetry576
end QatlibOpenQuestions.MUB6.Seed0Support
