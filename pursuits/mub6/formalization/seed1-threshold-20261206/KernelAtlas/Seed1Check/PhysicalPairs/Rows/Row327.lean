import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row327

private def oHint (j : Nat) : Nat := (if j < 359 then (if j < 353 then (if j < 350 then (if j < 349 then (if j = 348 then 0xbd230c516183c4cc8a149c96d7315bffcfd else 0) else (if j = 349 then 0xc1a3cc016c85c3ce2dbca1d4d76d58ffcfe else 0)) else (if j < 351 then (if j = 350 then 0xc1a38c1d58820b0d5998a255a79120ffd20 else 0) else (if j < 352 then (if j = 351 then 0xc7e53c156f7e8b9ed926ab93979512ffd2a else 0) else (if j = 352 then 0xc4e4eb6980830baffce3a45377ad41fad26 else 0)))) else (if j < 356 then (if j < 354 then (if j = 353 then 0xcb67cc0570788fcfbcc3b0d3975d09ffd2a else 0) else (if j < 355 then (if j = 354 then 0xc8e6bbb57d7c0f5fd4bdae93279520ffd13 else 0) else (if j = 355 then 0xc6a7fb998c77556ffc5caf93f74d3ef2d27 else 0))) else (if j < 357 then (if j = 356 then 0xca287bc58076529ffc8eb99317511ff412a else 0) else (if j < 358 then (if j = 357 then 0xca69dc0d9071d41ffc65b991c73555f0917 else 0) else (if j = 358 then 0xca292c1d84734fff80cab251d7853affd02 else 0))))) else (if j < 413 then (if j < 373 then (if j < 372 then (if j = 359 then 0xc9eafc096a6d162f68a4b894f71919ffcf1 else 0) else (if j = 372 then 0xcd2bac016a6d94cffc95c553a7010df291b else 0)) else (if j < 374 then (if j = 373 then 0xce2d7c79726757effc56c954267545f1ced else 0) else (if j < 375 then (if j = 374 then 0xcd6c6c4d726a92efccb1bdd1f74925ffcf4 else 0) else (if j = 375 then 0xcaab6be9816dd38ffc97c711673542e7123 else 0)))) else (if j < 452 then (if j < 441 then (if j = 413 then 0x6230041147d3cb3707ff4d552d49982ffc8 else 0) else (if j < 450 then (if j = 441 then 0xcd6b9c55726b15effc70c0d366ed37fe0db else 0) else (if j = 450 then 0xcd2d1c797e66546ffc86ca1186e95df34d8 else 0))) else (if j < 454 then (if j = 452 then 0xcc2cec0d6768d5fffc94d0d376c92de8505 else 0) else (if j < 612 then (if j = 454 then 0xcd6f9c9d8061544ffc90d3d076c179e78de else 0) else (if j = 612 then 0x74f225bce5b90daffdef95871d8e74629bc else 0))))))

private def uHint (j : Nat) : Nat := (if j < 549 then (if j < 477 then (if j = 440 then 0x803ca37186c2ce3afef25a21a72350d8401 else 0) else (if j < 484 then (if j = 477 then 0x803acffd974a5718b5aff413171a68405c4 else 0) else (if j = 484 then 0x80396ffda63fd6790dbdee53a74a843cdb6 else 0))) else (if j < 575 then (if j < 569 then (if j = 549 then 0x803c3461bfffe235f18c63d4af794660e7c else 0) else (if j = 569 then 0x800017e2559c168a194f7122795d83c6d22 else 0)) else (if j < 697 then (if j = 575 then 0x80001b31ae666ef4bdd5aa54a756005feb3 else 0) else (if j = 697 then 0x800015cb025a22d68e48925a07aa2b25b70 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 0 16 := by
  exact cached_segment 327 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 16 16 := by
  exact cached_segment 327 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 32 16 := by
  exact cached_segment 327 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 48 16 := by
  exact cached_segment 327 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 64 16 := by
  exact cached_segment 327 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 80 16 := by
  exact cached_segment 327 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 96 16 := by
  exact cached_segment 327 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 112 16 := by
  exact cached_segment 327 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 128 16 := by
  exact cached_segment 327 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 144 16 := by
  exact cached_segment 327 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 160 16 := by
  exact cached_segment 327 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 176 16 := by
  exact cached_segment 327 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 192 16 := by
  exact cached_segment 327 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 208 16 := by
  exact cached_segment 327 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 224 16 := by
  exact cached_segment 327 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 240 16 := by
  exact cached_segment 327 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 256 16 := by
  exact cached_segment 327 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 272 16 := by
  exact cached_segment 327 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 288 16 := by
  exact cached_segment 327 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 304 16 := by
  exact cached_segment 327 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 320 16 := by
  exact cached_segment 327 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 336 16 := by
  exact cached_segment 327 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 352 16 := by
  exact cached_segment 327 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 368 16 := by
  exact cached_segment 327 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 384 16 := by
  exact cached_segment 327 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 400 16 := by
  exact cached_segment 327 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 416 16 := by
  exact cached_segment 327 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 432 16 := by
  exact cached_segment 327 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 327 oHint uHint (327+k)) 448 8 := by
  exact cached_segment 327 oHint uHint 448 8 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 327 328 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row327

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
