import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row312

private def oHint (j : Nat) : Nat := (if j < 587 then (if j < 513 then (if j < 465 then (if j < 461 then (if j < 460 then (if j = 458 then 0x79b4654c6fa0591ffe246e8b7e66338ed8c else 0) else (if j = 460 then 0x7f3445448e9bd97ffe147c496e966a8116a else 0)) else (if j < 463 then (if j = 461 then 0x78b475a05aa2d9dffe0e73cadeca4a84979 else 0) else (if j < 464 then (if j = 463 then 0x7ef3a5d094a1170ffdfd7789fea6788255d else 0) else (if j = 464 then 0x7cf3f4f4909b596ffe29798aae4e518597a else 0)))) else (if j < 509 then (if j < 508 then (if j = 465 then 0x7af3f560739e98affe2a7a8aae76797bd6b else 0) else (if j = 508 then 0x7f7435a4849c589ffe127589fe66638597c else 0)) else (if j < 510 then (if j = 509 then 0x7b74554063999a4ffe3c78caee22637f18c else 0) else (if j < 511 then (if j = 510 then 0x74f886e04bae56dffdd173c67f9e3d7a5c0 else 0) else (if j = 511 then 0xc82b4c518b6bc9dffd14be5376eca9eddaf else 0))))) else (if j < 518 then (if j < 515 then (if j < 514 then (if j = 513 then 0xcc6b6c458c648bbffd15c353c6e4b2f3d79 else 0) else (if j = 514 then 0xcf2c4c458360cd4ffd15ca5396c8deeed50 else 0)) else (if j < 516 then (if j = 515 then 0xceed7c696f620b7ffd38d2d296f4bce856e else 0) else (if j < 517 then (if j = 516 then 0xd1eecd31575eca7fe540cd52171854ffd8b else 0) else (if j = 517 then 0xccad5c7568660c8ffd19d0d3e69889ed197 else 0)))) else (if j < 584 then (if j < 519 then (if j = 518 then 0xcf2eed1d596809fffd21cf11d6c472f1db6 else 0) else (if j = 519 then 0xcded9c016d604d9ffd39d75336f0f8de541 else 0)) else (if j < 585 then (if j = 584 then 0xb2a77a89b47d8bbffcf6a516a734fed65db else 0) else (if j < 586 then (if j = 585 then 0xc1296b71a86d8ddffce7ae959700b2f35aa else 0) else (if j = 586 then 0xc129ebc59572ca5ffd06b5d526f0a1ed1c1 else 0)))))) else (if j < 597 then (if j < 592 then (if j < 589 then (if j < 588 then (if j = 587 then 0xb1277ac59f84464ffd37a5d70730fcd41de else 0) else (if j = 588 then 0xc26c3c8d6a75084ffd17b7d2e74c64f45e5 else 0)) else (if j < 590 then (if j = 589 then 0xc6a9ebd1a269502ffcc1b615869cbef6190 else 0) else (if j < 591 then (if j = 590 then 0xc76afbf58b6b4f0ffcdabf16466094f519e else 0) else (if j = 591 then 0xc9ad1cb5636c8b7ffd05c513d6b45df69c6 else 0)))) else (if j < 594 then (if j < 593 then (if j = 592 then 0xc86a8c319f6591ff94b8b4d6b63c84ffdac else 0) else (if j = 593 then 0xbfab3c2d837a4c1ffcc4b2d406dc80ede02 else 0)) else (if j < 595 then (if j = 594 then 0xc9abcc4d855ecf7f3d24bb5626bc81ffd7d else 0) else (if j < 596 then (if j = 595 then 0xcd6bac358662d01ffce0c516364499fc96a else 0) else (if j = 596 then 0xcaec0c2584668dfffcf9c6550670b7edd8a else 0))))) else (if j < 643 then (if j < 637 then (if j < 598 then (if j = 597 then 0xcf6eacc1615c8ebfa128c89516906dffd79 else 0) else (if j = 598 then 0xd4aecca961550e3ffd3ed25476c8a5fe11d else 0)) else (if j < 641 then (if j = 637 then 0x3b4f31b4d4be943997ff2ad84fb9cd7da38 else 0) else (if j < 642 then (if j = 641 then 0x3a4cc0fcacc3162a33ff2bd85fd5c284e1b else 0) else (if j = 642 then 0x3c8ca1b0b2bd94fa03ff25984f71b286656 else 0)))) else (if j < 707 then (if j < 644 then (if j = 643 then 0x3d4cb17caebad61a2bff26d9bfc5d1885ff else 0) else (if j = 644 then 0x3fccb224b7b4d529f7ff21d9cf59c888e33 else 0)) else (if j < 708 then (if j = 707 then 0x3e0b7020e8c3d799b3ff2e161ff19687650 else 0) else (if j < 709 then (if j = 708 then 0x43c9e0e4d5b8571a1bf923188ffdcf911f2 else 0) else (if j = 709 then 0x42499004cbbed97a43f42c97ffc9a390e10 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 551 then (if j < 377 then (if j < 365 then (if j < 361 then (if j < 345 then (if j = 343 then 0x800015da7d9f95da11a467a809dd3cbbd40 else 0) else (if j < 360 then (if j = 345 then 0x8000161e98a0d53ab55168e7aa0d20c1138 else 0) else (if j = 360 then 0x803ff75b40521afb7d0887123879ab7930a else 0))) else (if j < 362 then (if j = 361 then 0x803ff82b04499b0af55680d29869cc70325 else 0) else (if j < 363 then (if j = 362 then 0x803ff6faf35c603af1138253e84d937a721 else 0) else (if j = 363 then 0x803ff5c320561fac21098b1368917e79b0b else 0)))) else (if j < 368 then (if j < 366 then (if j = 365 then 0x803ff786d550dd6afd6a881288c9997caf4 else 0) else (if j < 367 then (if j = 366 then 0x803ff7371c415e3be92883d32875b26c735 else 0) else (if j = 367 then 0x803ff8dac041206ad9417ed2d8b9a17af16 else 0))) else (if j < 371 then (if j < 369 then (if j = 368 then 0x803ff676dd45debbf17e895338b19e6df1e else 0) else (if j = 369 then 0x803ff822903d5f4b1db1831308ddad70716 else 0)) else (if j < 376 then (if j = 371 then 0x803ff6667e63a3bab16b83550879707d318 else 0) else (if j = 376 then 0x803ff78ab54da32b4d24851358c56182314 else 0))))) else (if j < 536 then (if j < 532 then (if j < 440 then (if j = 377 then 0x803ff866804da24a517281d338e57383b05 else 0) else (if j < 531 then (if j = 440 then 0x80001788fda0205ac9e868a03a0e53d2c3b else 0) else (if j = 531 then 0x803be1fe03dcaaa879488adc3d0bff26842 else 0))) else (if j < 533 then (if j = 532 then 0x803b732978dd6cd7819d8adcbcdfff25c43 else 0) else (if j < 535 then (if j = 533 then 0x803ae225b0dcab5871888b1c8ccfff24c50 else 0) else (if j = 535 then 0x803ec37996e7aa272585851b9debff2502f else 0)))) else (if j < 547 then (if j < 544 then (if j = 536 then 0x803ff1c529f0b017bdb58adb3d5ff01b073 else 0) else (if j < 546 then (if j = 544 then 0x803ba3792ddeae7839878b9d1c9bff1e867 else 0) else (if j = 546 then 0x803c643d5adeac67e162869cdd37ff2244c else 0))) else (if j < 549 then (if j < 548 then (if j = 547 then 0x803cf4d125e06c066dcb861c4d6bff2543a else 0) else (if j = 548 then 0x803d26309ae12c95822b855ccd3bff2603b else 0)) else (if j < 550 then (if j = 549 then 0x803dd3e0fce7ade6c9dd889cbd3bff24439 else 0) else (if j = 550 then 0x803c43c92fe26b3761cc871c5d47ff24843 else 0)))))) else (if j < 573 then (if j < 566 then (if j < 563 then (if j < 553 then (if j = 551 then 0x803e354d21e52916e1af80dbddffff2343d else 0) else (if j < 562 then (if j = 553 then 0x803ec6d076e729c5fe20809c3dd7ff22041 else 0) else (if j = 562 then 0x803ffb0ded495b54d73d4e2c58895fe30ed else 0))) else (if j < 564 then (if j = 563 then 0x803ff9155f5be1161b5352ad08d54de20da else 0) else (if j < 565 then (if j = 564 then 0x803ff8c9ea3ae295b7604eebb9015fe2cde else 0) else (if j = 565 then 0x803ff93de855e06563114d6bc8dd47e2903 else 0)))) else (if j < 569 then (if j < 567 then (if j = 566 then 0x803ff7b5e34ca226eb2050aae8f96be34da else 0) else (if j < 568 then (if j = 567 then 0x803ffbb654509544fee4492b986167e2511 else 0) else (if j = 568 then 0x803ff93a2b589df5cece4caa58a95fe4909 else 0))) else (if j < 571 then (if j < 570 then (if j = 569 then 0x803ffa49df579a3607084f6bd8796be44e7 else 0) else (if j = 570 then 0x803ff8a58a5d26447f54536ba8c930e78f7 else 0)) else (if j < 572 then (if j = 571 then 0x803ff915856ce125ab0353eba88141e68fa else 0) else (if j = 572 then 0x803ffa1d9055e024ff4d54ebd8655be8cd4 else 0))))) else (if j < 766 then (if j < 744 then (if j < 574 then (if j = 573 then 0x803ffad5d967dd7422ef4febc8513ce6515 else 0) else (if j < 632 then (if j = 574 then 0x803ffa1e3e4d1ea46efd4d2a186942e7928 else 0) else (if j = 632 then 0x8000160a56af8458c6f385eb69bd08b10f9 else 0))) else (if j < 758 then (if j < 757 then (if j = 744 then 0x800018fced802083f7c862d7ea4e87bd0f8 else 0) else (if j = 757 then 0x8000188159959ff4f6ee6a995a327fb14fd else 0)) else (if j < 759 then (if j = 758 then 0x800018f0ed871f247ba364d87a6281bd8e7 else 0) else (if j = 759 then 0x8000187d5585df854b27681919fe6cb950b else 0)))) else (if j < 779 then (if j < 767 then (if j = 766 then 0x800014f20b7ca27dd52c50df09664fda4b8 else 0) else (if j < 777 then (if j = 767 then 0x80001575f283e3ecdd2d531f09665dce8d3 else 0) else (if j = 777 then 0x8000169ae883a0b8f91b66e5f8dfe45ac86 else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0x800015221384213de50a4f5f497a4ad80c5 else 0) else (if j = 780 then 0x800015bde48f24bb255d5a1f99766cbd4e2 else 0)) else (if j < 782 then (if j = 781 then 0x800015e5eb8a235c911b529f597e5ece0cb else 0) else (if j = 782 then 0x80001629d593a45bd519541f699a68c44dd else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 0 16 := by
  exact cached_segment 312 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 16 16 := by
  exact cached_segment 312 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 32 16 := by
  exact cached_segment 312 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 48 16 := by
  exact cached_segment 312 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 64 16 := by
  exact cached_segment 312 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 80 16 := by
  exact cached_segment 312 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 96 16 := by
  exact cached_segment 312 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 112 16 := by
  exact cached_segment 312 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 128 16 := by
  exact cached_segment 312 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 144 16 := by
  exact cached_segment 312 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 160 16 := by
  exact cached_segment 312 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 176 16 := by
  exact cached_segment 312 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 192 16 := by
  exact cached_segment 312 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 208 16 := by
  exact cached_segment 312 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 224 16 := by
  exact cached_segment 312 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 240 16 := by
  exact cached_segment 312 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 256 16 := by
  exact cached_segment 312 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 272 16 := by
  exact cached_segment 312 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 288 16 := by
  exact cached_segment 312 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 304 16 := by
  exact cached_segment 312 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 320 16 := by
  exact cached_segment 312 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 336 16 := by
  exact cached_segment 312 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 352 16 := by
  exact cached_segment 312 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 368 16 := by
  exact cached_segment 312 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 384 16 := by
  exact cached_segment 312 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 400 16 := by
  exact cached_segment 312 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 416 16 := by
  exact cached_segment 312 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 432 16 := by
  exact cached_segment 312 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 448 16 := by
  exact cached_segment 312 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 312 oHint uHint (312+k)) 464 7 := by
  exact cached_segment 312 oHint uHint 464 7 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 312 313 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row312

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
