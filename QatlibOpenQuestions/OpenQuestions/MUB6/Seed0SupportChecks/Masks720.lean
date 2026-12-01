module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks704To768
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks768To832
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks832To896
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks896To960

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Masks720

theorem verified : checkRange 720 checkMask 240 = true :=
  (checked_append 720 checkMask 112 128 (checked_append 720 checkMask 48 64 (checked_subrange checkMask Masks704To768.verified 720 48 (by decide) (by decide)) Masks768To832.verified) (checked_append 832 checkMask 64 64 Masks832To896.verified Masks896To960.verified))
#print axioms verified
end Masks720
end QatlibOpenQuestions.MUB6.Seed0Support
