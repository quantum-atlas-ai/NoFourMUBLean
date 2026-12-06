import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row295

private def oHint (j : Nat) : Nat := (if j < 471 then (if j < 388 then (if j < 384 then (if j < 318 then (if j = 315 then 0xb2b006b7dd486e95390c3fac658c669bfff else 0) else (if j < 329 then (if j = 318 then 0xa3b098276e4da4433231552aa4dc8a90bff else 0) else (if j = 329 then 0x9d72c7cf75491c250a625aabb4c49c843ff else 0))) else (if j < 386 then (if j < 385 then (if j = 384 then 0x383873301589625e674a6384effd1a84f08 else 0) else (if j = 385 then 0x3878a374298a220e27365b841ffd2b84727 else 0)) else (if j < 387 then (if j = 386 then 0x2f77e2445b80209edf6668c18ffd1186f2c else 0) else (if j = 387 then 0x3337f3285485e0ae2f4665434ffd1086b20 else 0)))) else (if j < 467 then (if j < 421 then (if j = 388 then 0x2df992d80283a34e8f7166837ffcfd81f3d else 0) else (if j < 466 then (if j = 421 then 0x79b3293b2c36d1c6dece8c2863d0e85c7ff else 0) else (if j = 466 then 0x3474e2e45f8d602e1b3b6583fffd427c708 else 0))) else (if j < 469 then (if j < 468 then (if j = 467 then 0x2eb742c81a8c62fe03636143effd2277351 else 0) else (if j = 468 then 0x3276c36c158fe2dd675865064ffd0d7a324 else 0)) else (if j < 470 then (if j = 469 then 0x2fb6f308488c61cd87576003dffd1c79754 else 0) else (if j = 470 then 0x2a3591dc7d82e02e976d67007ffd2f7af55 else 0))))) else (if j < 587 then (if j < 474 then (if j < 472 then (if j = 471 then 0x2bb4421098849f1e5f5c6d815ffd297e726 else 0) else (if j < 473 then (if j = 472 then 0x277a32a01884637dc39662c2effcdb7b793 else 0) else (if j = 473 then 0x2af5e1f84388616e777a6f437ffd087b32a else 0))) else (if j < 476 then (if j < 475 then (if j = 474 then 0x287732505d87213d7f916d038ffcd97bf5f else 0) else (if j = 475 then 0x253481148a84607e339f72819ffcf579f54 else 0)) else (if j < 582 then (if j = 476 then 0x28f4e2145690219d4b8a6783effcff7236e else 0) else (if j = 582 then 0x7843cee91e61401e91f1e20df5c492f7dc4 else 0)))) else (if j < 660 then (if j < 657 then (if j < 653 then (if j = 587 then 0x9dd49b46266425cc640197d6761cdaf1211 else 0) else (if j = 653 then 0x86c6fe6d4663801e25facd1105e4acfc1b3 else 0)) else (if j < 659 then (if j = 657 then 0x92492e15606b413e61b8c353a524a6ffdd7 else 0) else (if j = 659 then 0x833a60f0f78de2fc5f592e567ffd61a65e5 else 0))) else (if j < 663 then (if j < 661 then (if j = 660 then 0x7b3ad06d0c91a16ba39c2d149ffd5f9b237 else 0) else (if j = 661 then 0x7c3b30590e8ea28c1f7c3096effd409d61b else 0)) else (if j < 669 then (if j = 663 then 0x8c3d1110dd83e53d732a2b96affd28bedc6 else 0) else (if j = 669 then 0x807c408d1889e40caf3c32d74ffd21ab5f4 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 571 then (if j < 427 then (if j < 342 then (if j < 310 then (if j = 309 then 0x80001a15a964e247d628b6d7e6daf1555a8 else 0) else (if j < 312 then (if j = 310 then 0x80001aa1bd64aa86c5b5b71746b6da58dbf else 0) else (if j = 312 then 0x80001a819173690705b6b417b6e2d55adb8 else 0))) else (if j < 345 then (if j = 342 then 0x803ff7d66c431e5c8184a8131819b36a6d0 else 0) else (if j < 425 then (if j = 345 then 0x803ff70af45919ec2533a953b755c66a2db else 0) else (if j = 425 then 0x803b4ffd635c5d97d167fa5935ba5f3a9c9 else 0)))) else (if j < 434 then (if j < 430 then (if j = 427 then 0x803cefe0f282d85739baffd8357ea0341af else 0) else (if j < 432 then (if j = 430 then 0x803b9ffcef741b87a9a3fad985ae83341be else 0) else (if j = 432 then 0x803bdffcd88016b835b2fa19159a96309ca else 0))) else (if j < 438 then (if j < 435 then (if j = 434 then 0x803d8ffcba8557377de0fed8b59aa3311ae else 0) else (if j = 435 then 0x803c0ffc8b87d827e9dbf91a05ae9b2d9c2 else 0)) else (if j < 538 then (if j = 438 then 0x803e2fc860aa92a6fe16ffd87562cf2a9ad else 0) else (if j = 538 then 0x803ffa220c4cd9a54b4e58ab98a1adac563 else 0))))) else (if j < 754 then (if j < 631 then (if j < 573 then (if j = 571 then 0x8036a6b191ffdfa5b16372d80eb23a54d78 else 0) else (if j < 630 then (if j = 573 then 0x8037878988ffdfa4bd7370d6cf024a55d6d else 0) else (if j = 630 then 0x800016f1d96570d5a2665b21b64efb8cdba else 0))) else (if j < 632 then (if j = 631 then 0x80001899c63cf6e7c1c759e1a65f068e1a8 else 0) else (if j < 753 then (if j = 632 then 0x80001485ed742ac82a6b59e2566f088ada6 else 0) else (if j = 753 then 0x800015760e8c655cc0e2645ae93667b2d42 else 0)))) else (if j < 778 then (if j < 760 then (if j = 754 then 0x800014762d89237d0d1b671b592e5fb313a else 0) else (if j < 761 then (if j = 760 then 0x800014a2297a24fe64e26299d92a60be537 else 0) else (if j = 761 then 0x800015923a8a230cd4d6659be9225eaf94a else 0))) else (if j < 781 then (if j < 780 then (if j = 778 then 0x800018194679a045bf5b7494aa2e7e9697c else 0) else (if j = 780 then 0x800017e15589e1b52f257554aa468291984 else 0)) else (if j < 782 then (if j = 781 then 0x800018d14187dda6170c7714ba66848dd82 else 0) else (if j = 782 then 0x800018b14f93df5586de7794aa828789589 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 0 16 := by
  exact threshold_segment 295 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 16 16 := by
  exact threshold_segment 295 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 32 16 := by
  exact threshold_segment 295 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 48 16 := by
  exact threshold_segment 295 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 64 16 := by
  exact threshold_segment 295 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 80 16 := by
  exact threshold_segment 295 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 96 16 := by
  exact threshold_segment 295 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 112 16 := by
  exact threshold_segment 295 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 128 16 := by
  exact threshold_segment 295 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 144 16 := by
  exact threshold_segment 295 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 160 16 := by
  exact threshold_segment 295 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 176 16 := by
  exact threshold_segment 295 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 192 16 := by
  exact threshold_segment 295 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 208 16 := by
  exact threshold_segment 295 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 224 16 := by
  exact threshold_segment 295 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 240 16 := by
  exact threshold_segment 295 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 256 16 := by
  exact threshold_segment 295 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 272 16 := by
  exact threshold_segment 295 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 288 16 := by
  exact threshold_segment 295 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 304 16 := by
  exact threshold_segment 295 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 320 16 := by
  exact threshold_segment 295 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 336 16 := by
  exact threshold_segment 295 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 352 16 := by
  exact threshold_segment 295 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 368 16 := by
  exact threshold_segment 295 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 384 16 := by
  exact threshold_segment 295 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 400 16 := by
  exact threshold_segment 295 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 416 16 := by
  exact threshold_segment 295 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 432 16 := by
  exact threshold_segment 295 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 448 16 := by
  exact threshold_segment 295 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 464 16 := by
  exact threshold_segment 295 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 295 oHint uHint (295+k)) 480 8 := by
  exact threshold_segment 295 oHint uHint 480 8 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 295 296 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row295

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
