module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks192To256
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks256To320
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks320To384
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks384To448
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks448To512

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Masks240

theorem verified : checkRange 240 checkMask 240 = true :=
  (checked_append 240 checkMask 80 160 (checked_append 240 checkMask 16 64 (checked_subrange checkMask Masks192To256.verified 240 16 (by decide) (by decide)) Masks256To320.verified) (checked_append 320 checkMask 64 96 Masks320To384.verified (checked_append 384 checkMask 64 32 Masks384To448.verified (checked_subrange checkMask Masks448To512.verified 448 32 (by decide) (by decide)))))
#print axioms verified
end Masks240
end QatlibOpenQuestions.MUB6.Seed0Support
