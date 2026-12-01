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

namespace Masks960

private theorem block960 : checkRange 960 checkMask 12 = true := by decide +kernel
private theorem block972 : checkRange 972 checkMask 12 = true := by decide +kernel
private theorem block984 : checkRange 984 checkMask 12 = true := by decide +kernel
private theorem block996 : checkRange 996 checkMask 12 = true := by decide +kernel
private theorem block1008 : checkRange 1008 checkMask 12 = true := by decide +kernel
private theorem block1020 : checkRange 1020 checkMask 12 = true := by decide +kernel
private theorem block1032 : checkRange 1032 checkMask 12 = true := by decide +kernel
private theorem block1044 : checkRange 1044 checkMask 12 = true := by decide +kernel
private theorem block1056 : checkRange 1056 checkMask 12 = true := by decide +kernel
private theorem block1068 : checkRange 1068 checkMask 12 = true := by decide +kernel
private theorem block1080 : checkRange 1080 checkMask 12 = true := by decide +kernel
private theorem block1092 : checkRange 1092 checkMask 12 = true := by decide +kernel
private theorem block1104 : checkRange 1104 checkMask 12 = true := by decide +kernel
private theorem block1116 : checkRange 1116 checkMask 12 = true := by decide +kernel
private theorem block1128 : checkRange 1128 checkMask 12 = true := by decide +kernel
private theorem block1140 : checkRange 1140 checkMask 12 = true := by decide +kernel
private theorem block1152 : checkRange 1152 checkMask 12 = true := by decide +kernel
private theorem block1164 : checkRange 1164 checkMask 12 = true := by decide +kernel
private theorem block1176 : checkRange 1176 checkMask 12 = true := by decide +kernel
private theorem block1188 : checkRange 1188 checkMask 12 = true := by decide +kernel
theorem verified : checkRange 960 checkMask 240 = true :=
  (checked_append 960 checkMask 120 120 (checked_append 960 checkMask 60 60 (checked_append 960 checkMask 24 36 (checked_append 960 checkMask 12 12 block960 block972) (checked_append 984 checkMask 12 24 block984 (checked_append 996 checkMask 12 12 block996 block1008))) (checked_append 1020 checkMask 24 36 (checked_append 1020 checkMask 12 12 block1020 block1032) (checked_append 1044 checkMask 12 24 block1044 (checked_append 1056 checkMask 12 12 block1056 block1068)))) (checked_append 1080 checkMask 60 60 (checked_append 1080 checkMask 24 36 (checked_append 1080 checkMask 12 12 block1080 block1092) (checked_append 1104 checkMask 12 24 block1104 (checked_append 1116 checkMask 12 12 block1116 block1128))) (checked_append 1140 checkMask 24 36 (checked_append 1140 checkMask 12 12 block1140 block1152) (checked_append 1164 checkMask 12 24 block1164 (checked_append 1176 checkMask 12 12 block1176 block1188)))))
#print axioms verified
end Masks960
end QatlibOpenQuestions.MUB6.Seed0Support
