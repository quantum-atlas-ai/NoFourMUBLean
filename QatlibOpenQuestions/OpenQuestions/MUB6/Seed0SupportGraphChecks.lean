module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraphLogic

/-! Finite checks on the four seed-0 support domains.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem covers_checked : checkRange 0 checkCover 741 = true := by decide +kernel
theorem actual_domains : ∀ k : Fin 4, ∀ v : Fin 741, (domain k).testBit v.val = decide (k ≤ rank v) := by
  decide +kernel

private theorem masks0 : checkRange 0 checkMask 12 = true := by decide +kernel
private theorem masks12 : checkRange 12 checkMask 12 = true := by decide +kernel
private theorem masks24 : checkRange 24 checkMask 12 = true := by decide +kernel
private theorem masks36 : checkRange 36 checkMask 12 = true := by decide +kernel
private theorem masks48 : checkRange 48 checkMask 12 = true := by decide +kernel
private theorem masks60 : checkRange 60 checkMask 12 = true := by decide +kernel
private theorem masks72 : checkRange 72 checkMask 12 = true := by decide +kernel
private theorem masks84 : checkRange 84 checkMask 12 = true := by decide +kernel
private theorem masks96 : checkRange 96 checkMask 12 = true := by decide +kernel
private theorem masks108 : checkRange 108 checkMask 12 = true := by decide +kernel
private theorem masks120 : checkRange 120 checkMask 12 = true := by decide +kernel
private theorem masks132 : checkRange 132 checkMask 12 = true := by decide +kernel
private theorem masks144 : checkRange 144 checkMask 12 = true := by decide +kernel
private theorem masks156 : checkRange 156 checkMask 12 = true := by decide +kernel
private theorem masks168 : checkRange 168 checkMask 12 = true := by decide +kernel
private theorem masks180 : checkRange 180 checkMask 12 = true := by decide +kernel
private theorem masks192 : checkRange 192 checkMask 12 = true := by decide +kernel
private theorem masks204 : checkRange 204 checkMask 12 = true := by decide +kernel
private theorem masks216 : checkRange 216 checkMask 12 = true := by decide +kernel
private theorem masks228 : checkRange 228 checkMask 12 = true := by decide +kernel
private theorem masks240 : checkRange 240 checkMask 12 = true := by decide +kernel
private theorem masks252 : checkRange 252 checkMask 12 = true := by decide +kernel
private theorem masks264 : checkRange 264 checkMask 12 = true := by decide +kernel
private theorem masks276 : checkRange 276 checkMask 12 = true := by decide +kernel
private theorem masks288 : checkRange 288 checkMask 12 = true := by decide +kernel
private theorem masks300 : checkRange 300 checkMask 12 = true := by decide +kernel
private theorem masks312 : checkRange 312 checkMask 12 = true := by decide +kernel
private theorem masks324 : checkRange 324 checkMask 12 = true := by decide +kernel
private theorem masks336 : checkRange 336 checkMask 12 = true := by decide +kernel
private theorem masks348 : checkRange 348 checkMask 12 = true := by decide +kernel
private theorem masks360 : checkRange 360 checkMask 12 = true := by decide +kernel
private theorem masks372 : checkRange 372 checkMask 12 = true := by decide +kernel
private theorem masks384 : checkRange 384 checkMask 12 = true := by decide +kernel
private theorem masks396 : checkRange 396 checkMask 12 = true := by decide +kernel
private theorem masks408 : checkRange 408 checkMask 12 = true := by decide +kernel
private theorem masks420 : checkRange 420 checkMask 12 = true := by decide +kernel
private theorem masks432 : checkRange 432 checkMask 12 = true := by decide +kernel
private theorem masks444 : checkRange 444 checkMask 12 = true := by decide +kernel
private theorem masks456 : checkRange 456 checkMask 12 = true := by decide +kernel
private theorem masks468 : checkRange 468 checkMask 12 = true := by decide +kernel
private theorem masks480 : checkRange 480 checkMask 12 = true := by decide +kernel
private theorem masks492 : checkRange 492 checkMask 12 = true := by decide +kernel
private theorem masks504 : checkRange 504 checkMask 12 = true := by decide +kernel
private theorem masks516 : checkRange 516 checkMask 12 = true := by decide +kernel
private theorem masks528 : checkRange 528 checkMask 12 = true := by decide +kernel
private theorem masks540 : checkRange 540 checkMask 12 = true := by decide +kernel
private theorem masks552 : checkRange 552 checkMask 12 = true := by decide +kernel
private theorem masks564 : checkRange 564 checkMask 12 = true := by decide +kernel
private theorem masks576 : checkRange 576 checkMask 12 = true := by decide +kernel
private theorem masks588 : checkRange 588 checkMask 12 = true := by decide +kernel
private theorem masks600 : checkRange 600 checkMask 12 = true := by decide +kernel
private theorem masks612 : checkRange 612 checkMask 12 = true := by decide +kernel
private theorem masks624 : checkRange 624 checkMask 12 = true := by decide +kernel
private theorem masks636 : checkRange 636 checkMask 12 = true := by decide +kernel
private theorem masks648 : checkRange 648 checkMask 12 = true := by decide +kernel
private theorem masks660 : checkRange 660 checkMask 12 = true := by decide +kernel
private theorem masks672 : checkRange 672 checkMask 12 = true := by decide +kernel
private theorem masks684 : checkRange 684 checkMask 12 = true := by decide +kernel
private theorem masks696 : checkRange 696 checkMask 12 = true := by decide +kernel
private theorem masks708 : checkRange 708 checkMask 12 = true := by decide +kernel
private theorem masks720 : checkRange 720 checkMask 12 = true := by decide +kernel
private theorem masks732 : checkRange 732 checkMask 12 = true := by decide +kernel
private theorem masks744 : checkRange 744 checkMask 12 = true := by decide +kernel
private theorem masks756 : checkRange 756 checkMask 12 = true := by decide +kernel
private theorem masks768 : checkRange 768 checkMask 12 = true := by decide +kernel
private theorem masks780 : checkRange 780 checkMask 12 = true := by decide +kernel
private theorem masks792 : checkRange 792 checkMask 12 = true := by decide +kernel
private theorem masks804 : checkRange 804 checkMask 12 = true := by decide +kernel
private theorem masks816 : checkRange 816 checkMask 12 = true := by decide +kernel
private theorem masks828 : checkRange 828 checkMask 12 = true := by decide +kernel
private theorem masks840 : checkRange 840 checkMask 12 = true := by decide +kernel
private theorem masks852 : checkRange 852 checkMask 12 = true := by decide +kernel
private theorem masks864 : checkRange 864 checkMask 12 = true := by decide +kernel
private theorem masks876 : checkRange 876 checkMask 12 = true := by decide +kernel
private theorem masks888 : checkRange 888 checkMask 12 = true := by decide +kernel
private theorem masks900 : checkRange 900 checkMask 12 = true := by decide +kernel
private theorem masks912 : checkRange 912 checkMask 12 = true := by decide +kernel
private theorem masks924 : checkRange 924 checkMask 12 = true := by decide +kernel
private theorem masks936 : checkRange 936 checkMask 12 = true := by decide +kernel
private theorem masks948 : checkRange 948 checkMask 12 = true := by decide +kernel
private theorem masks960 : checkRange 960 checkMask 12 = true := by decide +kernel
private theorem masks972 : checkRange 972 checkMask 12 = true := by decide +kernel
private theorem masks984 : checkRange 984 checkMask 12 = true := by decide +kernel
private theorem masks996 : checkRange 996 checkMask 12 = true := by decide +kernel
private theorem masks1008 : checkRange 1008 checkMask 12 = true := by decide +kernel
private theorem masks1020 : checkRange 1020 checkMask 12 = true := by decide +kernel
private theorem masks1032 : checkRange 1032 checkMask 12 = true := by decide +kernel
private theorem masks1044 : checkRange 1044 checkMask 12 = true := by decide +kernel
private theorem masks1056 : checkRange 1056 checkMask 12 = true := by decide +kernel
private theorem masks1068 : checkRange 1068 checkMask 12 = true := by decide +kernel
private theorem masks1080 : checkRange 1080 checkMask 12 = true := by decide +kernel
private theorem masks1092 : checkRange 1092 checkMask 12 = true := by decide +kernel
private theorem masks1104 : checkRange 1104 checkMask 12 = true := by decide +kernel
private theorem masks1116 : checkRange 1116 checkMask 12 = true := by decide +kernel
private theorem masks1128 : checkRange 1128 checkMask 12 = true := by decide +kernel
private theorem masks1140 : checkRange 1140 checkMask 12 = true := by decide +kernel
private theorem masks1152 : checkRange 1152 checkMask 12 = true := by decide +kernel
private theorem masks1164 : checkRange 1164 checkMask 12 = true := by decide +kernel
private theorem masks1176 : checkRange 1176 checkMask 12 = true := by decide +kernel
private theorem masks1188 : checkRange 1188 checkMask 12 = true := by decide +kernel
private theorem masks1200 : checkRange 1200 checkMask 12 = true := by decide +kernel
private theorem masks1212 : checkRange 1212 checkMask 12 = true := by decide +kernel
private theorem masks1224 : checkRange 1224 checkMask 12 = true := by decide +kernel
private theorem masks1236 : checkRange 1236 checkMask 12 = true := by decide +kernel
private theorem masks1248 : checkRange 1248 checkMask 12 = true := by decide +kernel
private theorem masks1260 : checkRange 1260 checkMask 12 = true := by decide +kernel
private theorem masks1272 : checkRange 1272 checkMask 12 = true := by decide +kernel
private theorem masks1284 : checkRange 1284 checkMask 12 = true := by decide +kernel
private theorem masks1296 : checkRange 1296 checkMask 12 = true := by decide +kernel
private theorem masks1308 : checkRange 1308 checkMask 12 = true := by decide +kernel
private theorem masks1320 : checkRange 1320 checkMask 12 = true := by decide +kernel
private theorem masks1332 : checkRange 1332 checkMask 12 = true := by decide +kernel
private theorem masks1344 : checkRange 1344 checkMask 12 = true := by decide +kernel
private theorem masks1356 : checkRange 1356 checkMask 12 = true := by decide +kernel
private theorem masks1368 : checkRange 1368 checkMask 12 = true := by decide +kernel
private theorem masks1380 : checkRange 1380 checkMask 12 = true := by decide +kernel
private theorem masks1392 : checkRange 1392 checkMask 12 = true := by decide +kernel
private theorem masks1404 : checkRange 1404 checkMask 12 = true := by decide +kernel
private theorem masks1416 : checkRange 1416 checkMask 12 = true := by decide +kernel
private theorem masks1428 : checkRange 1428 checkMask 12 = true := by decide +kernel
private theorem masks1440 : checkRange 1440 checkMask 12 = true := by decide +kernel
private theorem masks1452 : checkRange 1452 checkMask 12 = true := by decide +kernel
private theorem masks1464 : checkRange 1464 checkMask 12 = true := by decide +kernel
private theorem masks1476 : checkRange 1476 checkMask 12 = true := by decide +kernel
private theorem masks1488 : checkRange 1488 checkMask 12 = true := by decide +kernel
private theorem masks1500 : checkRange 1500 checkMask 12 = true := by decide +kernel
private theorem masks1512 : checkRange 1512 checkMask 12 = true := by decide +kernel
private theorem masks1524 : checkRange 1524 checkMask 12 = true := by decide +kernel
private theorem masks1536 : checkRange 1536 checkMask 12 = true := by decide +kernel
private theorem masks1548 : checkRange 1548 checkMask 12 = true := by decide +kernel
private theorem masks1560 : checkRange 1560 checkMask 12 = true := by decide +kernel
private theorem masks1572 : checkRange 1572 checkMask 11 = true := by decide +kernel
theorem masks_checked : checkRange 0 checkMask 1583 = true :=
  (checked_append 0 checkMask 792 791 (checked_append 0 checkMask 396 396 (checked_append 0 checkMask 192 204 (checked_append 0 checkMask 96 96 (checked_append 0 checkMask 48 48 (checked_append 0 checkMask 24 24 (checked_append 0 checkMask 12 12 masks0 masks12) (checked_append 24 checkMask 12 12 masks24 masks36)) (checked_append 48 checkMask 24 24 (checked_append 48 checkMask 12 12 masks48 masks60) (checked_append 72 checkMask 12 12 masks72 masks84))) (checked_append 96 checkMask 48 48 (checked_append 96 checkMask 24 24 (checked_append 96 checkMask 12 12 masks96 masks108) (checked_append 120 checkMask 12 12 masks120 masks132)) (checked_append 144 checkMask 24 24 (checked_append 144 checkMask 12 12 masks144 masks156) (checked_append 168 checkMask 12 12 masks168 masks180)))) (checked_append 192 checkMask 96 108 (checked_append 192 checkMask 48 48 (checked_append 192 checkMask 24 24 (checked_append 192 checkMask 12 12 masks192 masks204) (checked_append 216 checkMask 12 12 masks216 masks228)) (checked_append 240 checkMask 24 24 (checked_append 240 checkMask 12 12 masks240 masks252) (checked_append 264 checkMask 12 12 masks264 masks276))) (checked_append 288 checkMask 48 60 (checked_append 288 checkMask 24 24 (checked_append 288 checkMask 12 12 masks288 masks300) (checked_append 312 checkMask 12 12 masks312 masks324)) (checked_append 336 checkMask 24 36 (checked_append 336 checkMask 12 12 masks336 masks348) (checked_append 360 checkMask 12 24 masks360 (checked_append 372 checkMask 12 12 masks372 masks384)))))) (checked_append 396 checkMask 192 204 (checked_append 396 checkMask 96 96 (checked_append 396 checkMask 48 48 (checked_append 396 checkMask 24 24 (checked_append 396 checkMask 12 12 masks396 masks408) (checked_append 420 checkMask 12 12 masks420 masks432)) (checked_append 444 checkMask 24 24 (checked_append 444 checkMask 12 12 masks444 masks456) (checked_append 468 checkMask 12 12 masks468 masks480))) (checked_append 492 checkMask 48 48 (checked_append 492 checkMask 24 24 (checked_append 492 checkMask 12 12 masks492 masks504) (checked_append 516 checkMask 12 12 masks516 masks528)) (checked_append 540 checkMask 24 24 (checked_append 540 checkMask 12 12 masks540 masks552) (checked_append 564 checkMask 12 12 masks564 masks576)))) (checked_append 588 checkMask 96 108 (checked_append 588 checkMask 48 48 (checked_append 588 checkMask 24 24 (checked_append 588 checkMask 12 12 masks588 masks600) (checked_append 612 checkMask 12 12 masks612 masks624)) (checked_append 636 checkMask 24 24 (checked_append 636 checkMask 12 12 masks636 masks648) (checked_append 660 checkMask 12 12 masks660 masks672))) (checked_append 684 checkMask 48 60 (checked_append 684 checkMask 24 24 (checked_append 684 checkMask 12 12 masks684 masks696) (checked_append 708 checkMask 12 12 masks708 masks720)) (checked_append 732 checkMask 24 36 (checked_append 732 checkMask 12 12 masks732 masks744) (checked_append 756 checkMask 12 24 masks756 (checked_append 768 checkMask 12 12 masks768 masks780))))))) (checked_append 792 checkMask 396 395 (checked_append 792 checkMask 192 204 (checked_append 792 checkMask 96 96 (checked_append 792 checkMask 48 48 (checked_append 792 checkMask 24 24 (checked_append 792 checkMask 12 12 masks792 masks804) (checked_append 816 checkMask 12 12 masks816 masks828)) (checked_append 840 checkMask 24 24 (checked_append 840 checkMask 12 12 masks840 masks852) (checked_append 864 checkMask 12 12 masks864 masks876))) (checked_append 888 checkMask 48 48 (checked_append 888 checkMask 24 24 (checked_append 888 checkMask 12 12 masks888 masks900) (checked_append 912 checkMask 12 12 masks912 masks924)) (checked_append 936 checkMask 24 24 (checked_append 936 checkMask 12 12 masks936 masks948) (checked_append 960 checkMask 12 12 masks960 masks972)))) (checked_append 984 checkMask 96 108 (checked_append 984 checkMask 48 48 (checked_append 984 checkMask 24 24 (checked_append 984 checkMask 12 12 masks984 masks996) (checked_append 1008 checkMask 12 12 masks1008 masks1020)) (checked_append 1032 checkMask 24 24 (checked_append 1032 checkMask 12 12 masks1032 masks1044) (checked_append 1056 checkMask 12 12 masks1056 masks1068))) (checked_append 1080 checkMask 48 60 (checked_append 1080 checkMask 24 24 (checked_append 1080 checkMask 12 12 masks1080 masks1092) (checked_append 1104 checkMask 12 12 masks1104 masks1116)) (checked_append 1128 checkMask 24 36 (checked_append 1128 checkMask 12 12 masks1128 masks1140) (checked_append 1152 checkMask 12 24 masks1152 (checked_append 1164 checkMask 12 12 masks1164 masks1176)))))) (checked_append 1188 checkMask 192 203 (checked_append 1188 checkMask 96 96 (checked_append 1188 checkMask 48 48 (checked_append 1188 checkMask 24 24 (checked_append 1188 checkMask 12 12 masks1188 masks1200) (checked_append 1212 checkMask 12 12 masks1212 masks1224)) (checked_append 1236 checkMask 24 24 (checked_append 1236 checkMask 12 12 masks1236 masks1248) (checked_append 1260 checkMask 12 12 masks1260 masks1272))) (checked_append 1284 checkMask 48 48 (checked_append 1284 checkMask 24 24 (checked_append 1284 checkMask 12 12 masks1284 masks1296) (checked_append 1308 checkMask 12 12 masks1308 masks1320)) (checked_append 1332 checkMask 24 24 (checked_append 1332 checkMask 12 12 masks1332 masks1344) (checked_append 1356 checkMask 12 12 masks1356 masks1368)))) (checked_append 1380 checkMask 96 107 (checked_append 1380 checkMask 48 48 (checked_append 1380 checkMask 24 24 (checked_append 1380 checkMask 12 12 masks1380 masks1392) (checked_append 1404 checkMask 12 12 masks1404 masks1416)) (checked_append 1428 checkMask 24 24 (checked_append 1428 checkMask 12 12 masks1428 masks1440) (checked_append 1452 checkMask 12 12 masks1452 masks1464))) (checked_append 1476 checkMask 48 59 (checked_append 1476 checkMask 24 24 (checked_append 1476 checkMask 12 12 masks1476 masks1488) (checked_append 1500 checkMask 12 12 masks1500 masks1512)) (checked_append 1524 checkMask 24 35 (checked_append 1524 checkMask 12 12 masks1524 masks1536) (checked_append 1548 checkMask 12 23 masks1548 (checked_append 1560 checkMask 12 11 masks1560 masks1572))))))))

private theorem symmetry0 : checkRange 0 checkSym 12 = true := by decide +kernel
private theorem symmetry12 : checkRange 12 checkSym 12 = true := by decide +kernel
private theorem symmetry24 : checkRange 24 checkSym 12 = true := by decide +kernel
private theorem symmetry36 : checkRange 36 checkSym 12 = true := by decide +kernel
private theorem symmetry48 : checkRange 48 checkSym 12 = true := by decide +kernel
private theorem symmetry60 : checkRange 60 checkSym 12 = true := by decide +kernel
private theorem symmetry72 : checkRange 72 checkSym 12 = true := by decide +kernel
private theorem symmetry84 : checkRange 84 checkSym 12 = true := by decide +kernel
private theorem symmetry96 : checkRange 96 checkSym 12 = true := by decide +kernel
private theorem symmetry108 : checkRange 108 checkSym 12 = true := by decide +kernel
private theorem symmetry120 : checkRange 120 checkSym 12 = true := by decide +kernel
private theorem symmetry132 : checkRange 132 checkSym 12 = true := by decide +kernel
private theorem symmetry144 : checkRange 144 checkSym 12 = true := by decide +kernel
private theorem symmetry156 : checkRange 156 checkSym 12 = true := by decide +kernel
private theorem symmetry168 : checkRange 168 checkSym 12 = true := by decide +kernel
private theorem symmetry180 : checkRange 180 checkSym 12 = true := by decide +kernel
private theorem symmetry192 : checkRange 192 checkSym 12 = true := by decide +kernel
private theorem symmetry204 : checkRange 204 checkSym 12 = true := by decide +kernel
private theorem symmetry216 : checkRange 216 checkSym 12 = true := by decide +kernel
private theorem symmetry228 : checkRange 228 checkSym 12 = true := by decide +kernel
private theorem symmetry240 : checkRange 240 checkSym 12 = true := by decide +kernel
private theorem symmetry252 : checkRange 252 checkSym 12 = true := by decide +kernel
private theorem symmetry264 : checkRange 264 checkSym 12 = true := by decide +kernel
private theorem symmetry276 : checkRange 276 checkSym 12 = true := by decide +kernel
private theorem symmetry288 : checkRange 288 checkSym 12 = true := by decide +kernel
private theorem symmetry300 : checkRange 300 checkSym 12 = true := by decide +kernel
private theorem symmetry312 : checkRange 312 checkSym 12 = true := by decide +kernel
private theorem symmetry324 : checkRange 324 checkSym 12 = true := by decide +kernel
private theorem symmetry336 : checkRange 336 checkSym 12 = true := by decide +kernel
private theorem symmetry348 : checkRange 348 checkSym 12 = true := by decide +kernel
private theorem symmetry360 : checkRange 360 checkSym 12 = true := by decide +kernel
private theorem symmetry372 : checkRange 372 checkSym 12 = true := by decide +kernel
private theorem symmetry384 : checkRange 384 checkSym 12 = true := by decide +kernel
private theorem symmetry396 : checkRange 396 checkSym 12 = true := by decide +kernel
private theorem symmetry408 : checkRange 408 checkSym 12 = true := by decide +kernel
private theorem symmetry420 : checkRange 420 checkSym 12 = true := by decide +kernel
private theorem symmetry432 : checkRange 432 checkSym 12 = true := by decide +kernel
private theorem symmetry444 : checkRange 444 checkSym 12 = true := by decide +kernel
private theorem symmetry456 : checkRange 456 checkSym 12 = true := by decide +kernel
private theorem symmetry468 : checkRange 468 checkSym 12 = true := by decide +kernel
private theorem symmetry480 : checkRange 480 checkSym 12 = true := by decide +kernel
private theorem symmetry492 : checkRange 492 checkSym 12 = true := by decide +kernel
private theorem symmetry504 : checkRange 504 checkSym 12 = true := by decide +kernel
private theorem symmetry516 : checkRange 516 checkSym 12 = true := by decide +kernel
private theorem symmetry528 : checkRange 528 checkSym 12 = true := by decide +kernel
private theorem symmetry540 : checkRange 540 checkSym 12 = true := by decide +kernel
private theorem symmetry552 : checkRange 552 checkSym 12 = true := by decide +kernel
private theorem symmetry564 : checkRange 564 checkSym 12 = true := by decide +kernel
private theorem symmetry576 : checkRange 576 checkSym 12 = true := by decide +kernel
private theorem symmetry588 : checkRange 588 checkSym 12 = true := by decide +kernel
private theorem symmetry600 : checkRange 600 checkSym 12 = true := by decide +kernel
private theorem symmetry612 : checkRange 612 checkSym 12 = true := by decide +kernel
private theorem symmetry624 : checkRange 624 checkSym 12 = true := by decide +kernel
private theorem symmetry636 : checkRange 636 checkSym 12 = true := by decide +kernel
private theorem symmetry648 : checkRange 648 checkSym 12 = true := by decide +kernel
private theorem symmetry660 : checkRange 660 checkSym 12 = true := by decide +kernel
private theorem symmetry672 : checkRange 672 checkSym 12 = true := by decide +kernel
private theorem symmetry684 : checkRange 684 checkSym 12 = true := by decide +kernel
private theorem symmetry696 : checkRange 696 checkSym 12 = true := by decide +kernel
private theorem symmetry708 : checkRange 708 checkSym 12 = true := by decide +kernel
private theorem symmetry720 : checkRange 720 checkSym 12 = true := by decide +kernel
private theorem symmetry732 : checkRange 732 checkSym 9 = true := by decide +kernel
theorem symmetry_checked : checkRange 0 checkSym 741 = true :=
  (checked_append 0 checkSym 372 369 (checked_append 0 checkSym 180 192 (checked_append 0 checkSym 84 96 (checked_append 0 checkSym 36 48 (checked_append 0 checkSym 12 24 symmetry0 (checked_append 12 checkSym 12 12 symmetry12 symmetry24)) (checked_append 36 checkSym 24 24 (checked_append 36 checkSym 12 12 symmetry36 symmetry48) (checked_append 60 checkSym 12 12 symmetry60 symmetry72))) (checked_append 84 checkSym 48 48 (checked_append 84 checkSym 24 24 (checked_append 84 checkSym 12 12 symmetry84 symmetry96) (checked_append 108 checkSym 12 12 symmetry108 symmetry120)) (checked_append 132 checkSym 24 24 (checked_append 132 checkSym 12 12 symmetry132 symmetry144) (checked_append 156 checkSym 12 12 symmetry156 symmetry168)))) (checked_append 180 checkSym 96 96 (checked_append 180 checkSym 48 48 (checked_append 180 checkSym 24 24 (checked_append 180 checkSym 12 12 symmetry180 symmetry192) (checked_append 204 checkSym 12 12 symmetry204 symmetry216)) (checked_append 228 checkSym 24 24 (checked_append 228 checkSym 12 12 symmetry228 symmetry240) (checked_append 252 checkSym 12 12 symmetry252 symmetry264))) (checked_append 276 checkSym 48 48 (checked_append 276 checkSym 24 24 (checked_append 276 checkSym 12 12 symmetry276 symmetry288) (checked_append 300 checkSym 12 12 symmetry300 symmetry312)) (checked_append 324 checkSym 24 24 (checked_append 324 checkSym 12 12 symmetry324 symmetry336) (checked_append 348 checkSym 12 12 symmetry348 symmetry360))))) (checked_append 372 checkSym 180 189 (checked_append 372 checkSym 84 96 (checked_append 372 checkSym 36 48 (checked_append 372 checkSym 12 24 symmetry372 (checked_append 384 checkSym 12 12 symmetry384 symmetry396)) (checked_append 408 checkSym 24 24 (checked_append 408 checkSym 12 12 symmetry408 symmetry420) (checked_append 432 checkSym 12 12 symmetry432 symmetry444))) (checked_append 456 checkSym 48 48 (checked_append 456 checkSym 24 24 (checked_append 456 checkSym 12 12 symmetry456 symmetry468) (checked_append 480 checkSym 12 12 symmetry480 symmetry492)) (checked_append 504 checkSym 24 24 (checked_append 504 checkSym 12 12 symmetry504 symmetry516) (checked_append 528 checkSym 12 12 symmetry528 symmetry540)))) (checked_append 552 checkSym 96 93 (checked_append 552 checkSym 48 48 (checked_append 552 checkSym 24 24 (checked_append 552 checkSym 12 12 symmetry552 symmetry564) (checked_append 576 checkSym 12 12 symmetry576 symmetry588)) (checked_append 600 checkSym 24 24 (checked_append 600 checkSym 12 12 symmetry600 symmetry612) (checked_append 624 checkSym 12 12 symmetry624 symmetry636))) (checked_append 648 checkSym 48 45 (checked_append 648 checkSym 24 24 (checked_append 648 checkSym 12 12 symmetry648 symmetry660) (checked_append 672 checkSym 12 12 symmetry672 symmetry684)) (checked_append 696 checkSym 24 21 (checked_append 696 checkSym 12 12 symmetry696 symmetry708) (checked_append 720 checkSym 12 9 symmetry720 symmetry732))))))

end QatlibOpenQuestions.MUB6.Seed0Support
