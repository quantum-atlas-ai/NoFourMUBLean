module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1408To1472
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1472To1536
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1536To1583

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Masks1440

theorem verified : checkRange 1440 checkMask 143 = true :=
  (checked_append 1440 checkMask 32 111 (checked_subrange checkMask Masks1408To1472.verified 1440 32 (by decide) (by decide)) (checked_append 1472 checkMask 64 47 Masks1472To1536.verified Masks1536To1583.verified))
#print axioms verified
end Masks1440
end QatlibOpenQuestions.MUB6.Seed0Support
