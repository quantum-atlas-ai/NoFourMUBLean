import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row426

private def oHint (j : Nat) : Nat := (if j = 474 then 0x3764e6422de606bffc594f7741b737ca4a2 else 0)

private def uHint (j : Nat) : Nat := (if j < 620 then (if j < 495 then (if j < 489 then (if j < 487 then (if j < 452 then (if j = 449 then 0x803e0ffd3567a381d67df8e7c299f078531 else 0) else (if j = 452 then 0x803fbffd1e58ed43e1aeffa5e2edd87b134 else 0)) else (if j < 488 then (if j = 487 then 0x80001959a093614709eb6be6165e6f86dd6 else 0) else (if j = 488 then 0x800019da007cdf86e1ec776685e261889c7 else 0))) else (if j < 493 then (if j < 491 then (if j = 489 then 0x80001a85a17be18799d571e6066a5188dd4 else 0) else (if j = 491 then 0x800019e5917ea5c74dcf70a436be62875d5 else 0)) else (if j < 494 then (if j = 493 then 0x800019c1e76c6027be0b76e4f61a4b8c5db else 0) else (if j = 494 then 0x8000196d69842526fa1f6ca3d6ca5f869ec else 0)))) else (if j < 575 then (if j < 520 then (if j < 499 then (if j = 495 then 0x800018619b8aa4f706156c2396a273879e4 else 0) else (if j = 499 then 0x800018cd6581e3981e246a6356ca548b1f6 else 0)) else (if j < 537 then (if j = 520 then 0x80001542c35862090e2b52e596d61c8a662 else 0) else (if j = 537 then 0x80001aba0d9892548a9d8da5a99d305aa70 else 0))) else (if j < 577 then (if j < 576 then (if j = 575 then 0x803ff595c4788e1b53435037967e939b4ad else 0) else (if j = 576 then 0x803ff599c384cdab1f2552f5d6c6a6924bc else 0)) else (if j < 601 then (if j = 577 then 0x803ff6499774087c37734f7516ea9e99cb7 else 0) else (if j < 603 then (if j = 601 then 0x8000188e155624b6e2685366065e5882e59 else 0) else (if j = 603 then 0x80001816145124374e8a52e5267e458426f else 0)))))) else (if j < 714 then (if j < 647 then (if j < 626 then (if j < 621 then (if j = 620 then 0x8038581a38f1ccc7516d80555ffd066d1ed else 0) else (if j = 621 then 0x803858aa29ed10d70d3a80950ffd016c9f7 else 0)) else (if j < 627 then (if j = 626 then 0x803877fdedee8eb8616381954ffd096c9e9 else 0) else (if j = 627 then 0x8037d7b5e9f58cd99d297f553ffd1a67df7 else 0))) else (if j < 667 then (if j < 658 then (if j = 647 then 0x803ff5a97c83cc6bf34952f3f74aa3900c2 else 0) else (if j = 658 then 0x803ff5952386c3fcabef56f0370ab294cd8 else 0)) else (if j < 670 then (if j = 667 then 0x8000198daf77d7894a44abdff715768e5e2 else 0) else (if j < 684 then (if j = 670 then 0x800019a5a68b5747028fb19e074d6989dfa else 0) else (if j = 684 then 0x8000cffdd717a55811808133a442578e124 else 0))))) else (if j < 778 then (if j < 766 then (if j < 762 then (if j = 714 then 0x8008efd64b0066c7b17281b154ba4d89543 else 0) else (if j = 762 then 0x803ff3eee6971f272e0c91b752f5bb839c9 else 0)) else (if j < 767 then (if j = 766 then 0x8034d733856cd5c9913c797ff5b9fe5c144 else 0) else (if j = 767 then 0x803557a379755988b10577bff5e1f25e942 else 0))) else (if j < 780 then (if j < 779 then (if j = 778 then 0x8034e7ab68735767e9717afff5b5fa60132 else 0) else (if j = 779 then 0x803577339477d5f9b8f376fff5be015b94a else 0)) else (if j < 781 then (if j = 780 then 0x803527eb6480d996e94d797ff5c5f561d30 else 0) else (if j < 782 then (if j = 781 then 0x8034f81f727a96c8511d763ff5e1fd5c943 else 0) else (if j = 782 then 0x803548636b86992764f7747ff5f5f75e942 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 426 oHint uHint (426+k)) 352 5 := by
  decide +kernel


theorem checked : Rows 426 427 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row426

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
