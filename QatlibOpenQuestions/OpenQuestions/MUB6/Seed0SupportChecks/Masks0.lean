module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks0To64
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks64To128
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks128To192
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks192To256

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Masks0

theorem verified : checkRange 0 checkMask 240 = true :=
  (checked_append 0 checkMask 128 112 (checked_append 0 checkMask 64 64 Masks0To64.verified Masks64To128.verified) (checked_append 128 checkMask 64 48 Masks128To192.verified (checked_subrange checkMask Masks192To256.verified 192 48 (by decide) (by decide))))
#print axioms verified
end Masks0
end QatlibOpenQuestions.MUB6.Seed0Support
