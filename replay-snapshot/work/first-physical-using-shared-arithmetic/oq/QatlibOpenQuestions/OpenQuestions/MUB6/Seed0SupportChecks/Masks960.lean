module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks960To1024
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1024To1088
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1088To1152
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1152To1216

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Masks960

theorem verified : checkRange 960 checkMask 240 = true :=
  (checked_append 960 checkMask 128 112 (checked_append 960 checkMask 64 64 Masks960To1024.verified Masks1024To1088.verified) (checked_append 1088 checkMask 64 48 Masks1088To1152.verified (checked_subrange checkMask Masks1152To1216.verified 1152 48 (by decide) (by decide))))
#print axioms verified
end Masks960
end QatlibOpenQuestions.MUB6.Seed0Support
