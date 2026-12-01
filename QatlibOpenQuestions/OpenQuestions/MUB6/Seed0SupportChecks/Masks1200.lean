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

namespace Masks1200

private theorem block1200 : checkRange 1200 checkMask 12 = true := by decide +kernel
private theorem block1212 : checkRange 1212 checkMask 12 = true := by decide +kernel
private theorem block1224 : checkRange 1224 checkMask 12 = true := by decide +kernel
private theorem block1236 : checkRange 1236 checkMask 12 = true := by decide +kernel
private theorem block1248 : checkRange 1248 checkMask 12 = true := by decide +kernel
private theorem block1260 : checkRange 1260 checkMask 12 = true := by decide +kernel
private theorem block1272 : checkRange 1272 checkMask 12 = true := by decide +kernel
private theorem block1284 : checkRange 1284 checkMask 12 = true := by decide +kernel
private theorem block1296 : checkRange 1296 checkMask 12 = true := by decide +kernel
private theorem block1308 : checkRange 1308 checkMask 12 = true := by decide +kernel
private theorem block1320 : checkRange 1320 checkMask 12 = true := by decide +kernel
private theorem block1332 : checkRange 1332 checkMask 12 = true := by decide +kernel
private theorem block1344 : checkRange 1344 checkMask 12 = true := by decide +kernel
private theorem block1356 : checkRange 1356 checkMask 12 = true := by decide +kernel
private theorem block1368 : checkRange 1368 checkMask 12 = true := by decide +kernel
private theorem block1380 : checkRange 1380 checkMask 12 = true := by decide +kernel
private theorem block1392 : checkRange 1392 checkMask 12 = true := by decide +kernel
private theorem block1404 : checkRange 1404 checkMask 12 = true := by decide +kernel
private theorem block1416 : checkRange 1416 checkMask 12 = true := by decide +kernel
private theorem block1428 : checkRange 1428 checkMask 12 = true := by decide +kernel
theorem verified : checkRange 1200 checkMask 240 = true :=
  (checked_append 1200 checkMask 120 120 (checked_append 1200 checkMask 60 60 (checked_append 1200 checkMask 24 36 (checked_append 1200 checkMask 12 12 block1200 block1212) (checked_append 1224 checkMask 12 24 block1224 (checked_append 1236 checkMask 12 12 block1236 block1248))) (checked_append 1260 checkMask 24 36 (checked_append 1260 checkMask 12 12 block1260 block1272) (checked_append 1284 checkMask 12 24 block1284 (checked_append 1296 checkMask 12 12 block1296 block1308)))) (checked_append 1320 checkMask 60 60 (checked_append 1320 checkMask 24 36 (checked_append 1320 checkMask 12 12 block1320 block1332) (checked_append 1344 checkMask 12 24 block1344 (checked_append 1356 checkMask 12 12 block1356 block1368))) (checked_append 1380 checkMask 24 36 (checked_append 1380 checkMask 12 12 block1380 block1392) (checked_append 1404 checkMask 12 24 block1404 (checked_append 1416 checkMask 12 12 block1416 block1428)))))
#print axioms verified
end Masks1200
end QatlibOpenQuestions.MUB6.Seed0Support
