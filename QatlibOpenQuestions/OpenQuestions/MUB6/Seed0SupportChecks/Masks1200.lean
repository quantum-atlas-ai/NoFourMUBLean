module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1152To1216
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1216To1280
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1280To1344
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1344To1408
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1408To1472

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Masks1200

theorem verified : checkRange 1200 checkMask 240 = true :=
  (checked_append 1200 checkMask 80 160 (checked_append 1200 checkMask 16 64 (checked_subrange checkMask Masks1152To1216.verified 1200 16 (by decide) (by decide)) Masks1216To1280.verified) (checked_append 1280 checkMask 64 96 Masks1280To1344.verified (checked_append 1344 checkMask 64 32 Masks1344To1408.verified (checked_subrange checkMask Masks1408To1472.verified 1408 32 (by decide) (by decide)))))
#print axioms verified
end Masks1200
end QatlibOpenQuestions.MUB6.Seed0Support
