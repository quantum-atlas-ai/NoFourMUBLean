module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross128To160
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross160To192
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross192To224
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross224To256
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SymmetryRows.Cross256To288

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Symmetry144

theorem verified : checkRange 144 checkSym 144 = true :=
  (checked_append 144 checkSym 48 96 (checked_append 144 checkSym 16 32 (checked_subrange checkSym Cross128To160.verified 144 16 (by decide) (by decide)) Cross160To192.verified) (checked_append 192 checkSym 32 64 Cross192To224.verified (checked_append 224 checkSym 32 32 Cross224To256.verified Cross256To288.verified)))
#print axioms verified
end Symmetry144
end QatlibOpenQuestions.MUB6.Seed0Support
