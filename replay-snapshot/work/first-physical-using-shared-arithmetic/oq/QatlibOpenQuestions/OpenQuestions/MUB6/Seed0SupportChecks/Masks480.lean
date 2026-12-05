module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0CheckedSubrange
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks448To512
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks512To576
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks576To640
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks640To704
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks704To768

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Masks480

theorem verified : checkRange 480 checkMask 240 = true :=
  (checked_append 480 checkMask 96 144 (checked_append 480 checkMask 32 64 (checked_subrange checkMask Masks448To512.verified 480 32 (by decide) (by decide)) Masks512To576.verified) (checked_append 576 checkMask 64 80 Masks576To640.verified (checked_append 640 checkMask 64 16 Masks640To704.verified (checked_subrange checkMask Masks704To768.verified 704 16 (by decide) (by decide)))))
#print axioms verified
end Masks480
end QatlibOpenQuestions.MUB6.Seed0Support
