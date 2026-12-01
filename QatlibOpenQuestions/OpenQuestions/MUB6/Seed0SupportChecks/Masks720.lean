module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraphLogic

/-! Numeric interval of the actual seed-0 support graph.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Masks720

private theorem block720 : checkRange 720 checkMask 12 = true := by decide +kernel
private theorem block732 : checkRange 732 checkMask 12 = true := by decide +kernel
private theorem block744 : checkRange 744 checkMask 12 = true := by decide +kernel
private theorem block756 : checkRange 756 checkMask 12 = true := by decide +kernel
private theorem block768 : checkRange 768 checkMask 12 = true := by decide +kernel
private theorem block780 : checkRange 780 checkMask 12 = true := by decide +kernel
private theorem block792 : checkRange 792 checkMask 12 = true := by decide +kernel
private theorem block804 : checkRange 804 checkMask 12 = true := by decide +kernel
private theorem block816 : checkRange 816 checkMask 12 = true := by decide +kernel
private theorem block828 : checkRange 828 checkMask 12 = true := by decide +kernel
private theorem block840 : checkRange 840 checkMask 12 = true := by decide +kernel
private theorem block852 : checkRange 852 checkMask 12 = true := by decide +kernel
private theorem block864 : checkRange 864 checkMask 12 = true := by decide +kernel
private theorem block876 : checkRange 876 checkMask 12 = true := by decide +kernel
private theorem block888 : checkRange 888 checkMask 12 = true := by decide +kernel
private theorem block900 : checkRange 900 checkMask 12 = true := by decide +kernel
private theorem block912 : checkRange 912 checkMask 12 = true := by decide +kernel
private theorem block924 : checkRange 924 checkMask 12 = true := by decide +kernel
private theorem block936 : checkRange 936 checkMask 12 = true := by decide +kernel
private theorem block948 : checkRange 948 checkMask 12 = true := by decide +kernel
theorem verified : checkRange 720 checkMask 240 = true :=
  (checked_append 720 checkMask 120 120 (checked_append 720 checkMask 60 60 (checked_append 720 checkMask 24 36 (checked_append 720 checkMask 12 12 block720 block732) (checked_append 744 checkMask 12 24 block744 (checked_append 756 checkMask 12 12 block756 block768))) (checked_append 780 checkMask 24 36 (checked_append 780 checkMask 12 12 block780 block792) (checked_append 804 checkMask 12 24 block804 (checked_append 816 checkMask 12 12 block816 block828)))) (checked_append 840 checkMask 60 60 (checked_append 840 checkMask 24 36 (checked_append 840 checkMask 12 12 block840 block852) (checked_append 864 checkMask 12 24 block864 (checked_append 876 checkMask 12 12 block876 block888))) (checked_append 900 checkMask 24 36 (checked_append 900 checkMask 12 12 block900 block912) (checked_append 924 checkMask 12 24 block924 (checked_append 936 checkMask 12 12 block936 block948)))))
#print axioms verified
end Masks720
end QatlibOpenQuestions.MUB6.Seed0Support
