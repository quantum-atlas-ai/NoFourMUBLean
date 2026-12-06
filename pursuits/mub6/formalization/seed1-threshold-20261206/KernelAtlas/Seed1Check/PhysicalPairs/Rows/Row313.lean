import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row313

private def oHint (j : Nat) : Nat := (if j < 452 then (if j < 374 then (if j < 359 then (if j < 357 then (if j = 356 then 0xb26719fd9e7e12fffcc1b0d5782cd9cade1 else 0) else (if j < 358 then (if j = 357 then 0xb06699d59f7e95cffc99ac94086502c05f6 else 0) else (if j = 358 then 0xad25f95db97e549ffcb2a7145898f6bda15 else 0))) else (if j < 372 then (if j = 359 then 0xb5292a19807994effccbb1562828a5dd1bf else 0) else (if j < 373 then (if j = 372 then 0xb769fa717576d2fffceabc957804b6d6daf else 0) else (if j = 373 then 0xb629aa616e78d5cffcbeb91557fcdbd25a8 else 0)))) else (if j < 442 then (if j < 375 then (if j = 374 then 0xb3a96a198d76539ffcdfb2149864c9d45c5 else 0) else (if j < 441 then (if j = 375 then 0xb5690a4d877912bffcdbbb138844edca1bd else 0) else (if j = 441 then 0xb5287a25867c959ffcaab2d50834c8d49c5 else 0))) else (if j < 450 then (if j < 449 then (if j = 442 then 0xb628ba69807a572ffc8eaed3d854eed71ab else 0) else (if j = 449 then 0xb7eb9a91517594fffce9c714a7e109ced60 else 0)) else (if j < 451 then (if j = 450 then 0xb6a94a5d807a943ffcbfb853684ce9d19ab else 0) else (if j = 451 then 0xb8eb9ab95275163ffccdbdd537f0e2de561 else 0))))) else (if j < 655 then (if j < 455 then (if j < 453 then (if j = 452 then 0xb8aa6a7d6877937ffce8c3d4a800cbd219c else 0) else (if j < 454 then (if j = 453 then 0xb6abfa695872d47ffcffc294f810d3d298a else 0) else (if j = 454 then 0xb6ea9a85717753affcdbbd92a8550bcf586 else 0))) else (if j < 649 then (if j = 455 then 0xb96caae94c7414affce4c3d3d80911ddd2a else 0) else (if j < 654 then (if j = 649 then 0x4acfc2af1990c01aab422438590899986c0 else 0) else (if j = 654 then 0x4a8eb22b2a9a401aff151cf8f91487a4eb2 else 0)))) else (if j < 712 then (if j < 656 then (if j = 655 then 0x5813938ee498001b7eed3471e8f4f09529e else 0) else (if j < 657 then (if j = 656 then 0x529291e30da4c01ca2b125b31990a8a32b3 else 0) else (if j = 657 then 0x5c53439ee09fc01c1aa635efe8fd0193aae else 0))) else (if j < 748 then (if j < 747 then (if j = 712 then 0x8215b9be3336e116fab9951d75cfff82850 else 0) else (if j = 747 then 0x81aa3ffd3e29a0683a086267b87c94adaa3 else 0)) else (if j < 751 then (if j = 748 then 0x7b2e1fedf0006248b1c847ee78b02fe621e else 0) else (if j = 751 then 0x76aaa9e7440da179dd8245afd8ac9bffd34 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 481 then (if j < 415 then (if j < 407 then (if j < 404 then (if j < 403 then (if j = 401 then 0x80303c6dce51dd88f5b9abe2a6ca85bb801 else 0) else (if j = 403 then 0x8009e82e36527147c56d76a7d651c6ffc5f else 0)) else (if j < 405 then (if j = 404 then 0x800998de5856f007593b79a8d609deffc3c else 0) else (if j < 406 then (if j = 405 then 0x800728be4e5a6d77915b78a8d625d6ffc41 else 0) else (if j = 406 then 0x800779766f5f6d06fd247ba9d5e1ebffc21 else 0)))) else (if j < 410 then (if j < 409 then (if j = 407 then 0x8008d89e455e6f57714777a89625d2ffc4d else 0) else (if j = 409 then 0x8008b8f63752ee77dd5e79e81639ccffc4e else 0)) else (if j < 411 then (if j = 410 then 0x800739a26555ee17651c7ee8f5d5dfffc32 else 0) else (if j < 414 then (if j = 411 then 0x8006097a4c5e6ad775507be9060dd8ffc34 else 0) else (if j = 414 then 0x800658921b5c2ea82d5878678635b6ffc73 else 0))))) else (if j < 457 then (if j < 443 then (if j < 440 then (if j = 415 then 0x800149964a5d715764e78227d579aeffc7e else 0) else (if j = 440 then 0x802e73f9679859fb46c956e8d7b22dffc03 else 0)) else (if j < 445 then (if j = 443 then 0x80351737c05e1ce4721a5d7cc651c7dc001 else 0) else (if j < 447 then (if j = 445 then 0x8035876bc65fda64662c5afd6645c9dc801 else 0) else (if j = 447 then 0x80362717cb5adae53a135b7de649cfd8001 else 0)))) else (if j < 460 then (if j < 459 then (if j = 457 then 0x8034564bb86c99e4d23d5f3bc639eed6401 else 0) else (if j = 459 then 0x8003e76a55626ce4e6455bad458b32cb801 else 0)) else (if j < 461 then (if j = 460 then 0x8005665e3963ec15ae785aac25d733cc001 else 0) else (if j < 477 then (if j = 461 then 0x8004a77627666cd53a4b5d2c159f3cca801 else 0) else (if j = 477 then 0x802fbc417a6b5a18d9f0aa2356c676be801 else 0)))))) else (if j < 542 then (if j < 537 then (if j < 484 then (if j < 482 then (if j = 481 then 0x802eabf9647859487a07a8a396ca75bf401 else 0) else (if j = 482 then 0x802ebc255b6f5b68b5f9a6e3f6d675bec01 else 0)) else (if j < 486 then (if j = 484 then 0x802ecc258665d9e909f7a5e396ea82bc801 else 0) else (if j < 506 then (if j = 486 then 0x802edc0d67751788d212a76396de7ebcc01 else 0) else (if j = 506 then 0x8033d6b3c1651bd43a3c60bad66dd7db001 else 0)))) else (if j < 539 then (if j < 538 then (if j = 537 then 0x8031d79933c3256685e06d230ae70a97001 else 0) else (if j = 538 then 0x8030d71538c027465df471e32a7b1b94401 else 0)) else (if j < 540 then (if j = 539 then 0x8032771509cb284655e770633ab71593c01 else 0) else (if j < 541 then (if j = 540 then 0x803286815dc9678625d87062bae30b96001 else 0) else (if j = 541 then 0x803166dd04c76826b9f472e37a6f2591001 else 0))))) else (if j < 559 then (if j < 555 then (if j < 554 then (if j = 542 then 0x8031e5fd52ca696651d574a31a772491001 else 0) else (if j = 554 then 0x8031d67d78c2a6a705af7062dacb2391001 else 0)) else (if j < 557 then (if j = 555 then 0x803365bda6cae6e6fd8c70227b131a91001 else 0) else (if j < 558 then (if j = 557 then 0x8031d59d84c726f6b5d873627abb2091001 else 0) else (if j = 558 then 0x803315158fcf2906a9b074229ac3238f801 else 0)))) else (if j < 561 then (if j < 560 then (if j = 559 then 0x803214cd89cb28d705c476a2aa7b358c401 else 0) else (if j = 560 then 0x8032b529adc76837898274e27ab74188401 else 0)) else (if j < 743 then (if j = 561 then 0x8032663d44c9a7d74db171e30abb2e8d001 else 0) else (if j < 759 then (if j = 743 then 0x800018dd2a9422a4a6f75e1d896654bc122 else 0) else (if j = 759 then 0x80001805697f6074cb5d60da996a39a25c3 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 0 16 := by
  exact cached_segment 313 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 16 16 := by
  exact cached_segment 313 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 32 16 := by
  exact cached_segment 313 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 48 16 := by
  exact cached_segment 313 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 64 16 := by
  exact cached_segment 313 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 80 16 := by
  exact cached_segment 313 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 96 16 := by
  exact cached_segment 313 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 112 16 := by
  exact cached_segment 313 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 128 16 := by
  exact cached_segment 313 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 144 16 := by
  exact cached_segment 313 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 160 16 := by
  exact cached_segment 313 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 176 16 := by
  exact cached_segment 313 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 192 16 := by
  exact cached_segment 313 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 208 16 := by
  exact cached_segment 313 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 224 16 := by
  exact cached_segment 313 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 240 16 := by
  exact cached_segment 313 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 256 16 := by
  exact cached_segment 313 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 272 16 := by
  exact cached_segment 313 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 288 16 := by
  exact cached_segment 313 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 304 16 := by
  exact cached_segment 313 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 320 16 := by
  exact cached_segment 313 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 336 16 := by
  exact cached_segment 313 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 352 16 := by
  exact cached_segment 313 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 368 16 := by
  exact cached_segment 313 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 384 16 := by
  exact cached_segment 313 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 400 16 := by
  exact cached_segment 313 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 416 16 := by
  exact cached_segment 313 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 432 16 := by
  exact cached_segment 313 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 448 16 := by
  exact cached_segment 313 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 313 oHint uHint (313+k)) 464 6 := by
  exact cached_segment 313 oHint uHint 464 6 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 313 314 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row313

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
