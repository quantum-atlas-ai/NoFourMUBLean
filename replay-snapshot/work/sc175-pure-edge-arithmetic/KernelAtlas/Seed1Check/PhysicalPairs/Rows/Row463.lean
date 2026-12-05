import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row463

private def oHint (j : Nat) : Nat := (if j < 625 then (if j < 622 then (if j < 620 then (if j = 619 then 0x977496e917ffe4a7c0dbcb4c580b7f694f8 else 0) else (if j < 621 then (if j = 620 then 0x9035b69cfbffe218f0dfd70bc85758718ca else 0) else (if j = 621 then 0x97f4673508ffe617d4b8cbcc181b86688f3 else 0))) else (if j < 623 then (if j = 622 then 0x9d3326890cffe6e7bcdcbd4d2877b861cec else 0) else (if j < 624 then (if j = 623 then 0x9af456c906ffe477dcf1c2cdc85ba7614e6 else 0) else (if j = 624 then 0x9533664913ffe3080111c0ccf853946d0e1 else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0x96f4063ce6ffe308ad14bf4e68b7ad648c1 else 0) else (if j < 627 then (if j = 626 then 0x933506f0d6ffe2f8e4e6cccd087b866a8c2 else 0) else (if j = 627 then 0x9573169cfeffe42838efc10cf85f936c8e0 else 0))) else (if j < 629 then (if j = 628 then 0x9ef30710f3ffe67738fdb38e7863e05d0eb else 0) else (if j < 632 then (if j = 629 then 0x99b2162105ffe4380117b44e389fbc664de else 0) else (if j = 632 then 0x85b886d0ddffd899c950e40b086b757586f else 0)))))

private def uHint (j : Nat) : Nat := (if j < 697 then (if j < 684 then (if j < 671 then (if j = 670 then 0x803ff8a326a254357585652e65fa927e582 else 0) else (if j = 671 then 0x803ff7434881dfe5f1656b70767e5d76975 else 0)) else (if j < 689 then (if j = 684 then 0x800aaffcd63927b5f65e915d569e0a6d27b else 0) else (if j < 691 then (if j = 689 then 0x803ff7bd1dc35799edfdc5e57751c364d78 else 0) else (if j = 691 then 0x803ff65d6bbf96291661c725b7c5ab69956 else 0)))) else (if j < 718 then (if j < 713 then (if j = 697 then 0x803ff7212dc317596239c0a74775dc61d59 else 0) else (if j = 713 then 0x80095ffd024066b5165c911d4682096f27d else 0)) else (if j < 723 then (if j = 718 then 0x800afffcf634a5963261901e165a0570a79 else 0) else (if j < 766 then (if j = 723 then 0x800beffd0d35a7160a398ede96660172270 else 0) else (if j = 766 then 0x800018fda38e5848b63497235a591a8b992 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 463 oHint uHint (463+k)) 304 16 := by
  decide +kernel


theorem checked : Rows 463 464 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row463

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
