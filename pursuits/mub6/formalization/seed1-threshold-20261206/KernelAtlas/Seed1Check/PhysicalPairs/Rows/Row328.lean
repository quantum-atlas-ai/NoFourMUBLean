import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row328

private def oHint (j : Nat) : Nat := (if j < 374 then (if j < 356 then (if j < 353 then (if j < 352 then (if j = 351 then 0xbee3db995f7fce5de960a7d7c7e4e9ffd0c else 0) else (if j = 352 then 0xbee39b116984cdaf5913a39757f505ffd02 else 0)) else (if j < 354 then (if j = 353 then 0xc2e5fb815d7b51def0fead1777c0d7ffd15 else 0) else (if j < 355 then (if j = 354 then 0xc0a50b3d687ed18f00f8aa9737ececffd02 else 0) else (if j = 355 then 0xc4e66b59667b562ffc76af16a7bceafd50e else 0)))) else (if j < 359 then (if j < 357 then (if j = 356 then 0xc8a72b995b79931ffca9b8d5d7b8cfff50b else 0) else (if j < 358 then (if j = 357 then 0xc7a7ebb16b76d52ffc7db714b7b502f9106 else 0) else (if j = 358 then 0xc2a71b8d7077921ef8f2add5b7ed00ffcf7 else 0))) else (if j < 372 then (if j = 359 then 0xc2287b794f74177ebcdeb258479ce1ffced else 0) else (if j < 373 then (if j = 372 then 0xcb29fbc14272553ffcb4c2d63780bdfd902 else 0) else (if j = 373 then 0xcbab0c11416f186ffc7ac4968724edfc0de else 0))))) else (if j < 450 then (if j < 441 then (if j < 375 then (if j = 374 then 0xc569bbad5a7114af40deb715c7cce8ffcf0 else 0) else (if j = 375 then 0xc8298b9d5d73144ffcadc2d427b0f5efd13 else 0)) else (if j < 442 then (if j = 441 then 0xc668dbb95273574f68a6b956b784f3ffcdc else 0) else (if j < 449 then (if j = 442 then 0xc72a6c39656e577f2894b9d5f7492bffcba else 0) else (if j = 449 then 0xc92ddc15376758cffc9dd61606d521e4cd9 else 0)))) else (if j < 453 then (if j < 451 then (if j = 450 then 0xcb2abc15526ed56ffc9ac494378505fd0cd else 0) else (if j < 452 then (if j = 451 then 0xcd6e3c9d2f65195fd48dce96b6c90fffc95 else 0) else (if j = 452 then 0xca6adbc13c6fd66ffcb0cb95c75cdef28f7 else 0))) else (if j < 454 then (if j = 453 then 0xc9ed5bd1326957cffcb9cc564748e1f2ced else 0) else (if j < 455 then (if j = 454 then 0xcaacbc21526ad57ffca6cc13377521f04da else 0) else (if j = 455 then 0xcc703cd9355dd76ffcabda1506b946f5875 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 477 then (if j < 410 then (if j < 404 then (if j = 401 then 0x803afffe1526ddb8b154eed576fe4f48db1 else 0) else (if j = 404 then 0x8000195a634f70b7b90b92e4a5ea22c5cbd else 0)) else (if j < 440 then (if j = 410 then 0x80001a0a6952acb7e90096a4a5da22bd4d3 else 0) else (if j = 440 then 0x8034b41976b6537a66dc66a3773709d5801 else 0))) else (if j < 484 then (if j < 482 then (if j = 477 then 0x803aeffd7852d70895b3edd6f6de585895f else 0) else (if j = 482 then 0x8039fffd3d58592841caeb5826f2665993f else 0)) else (if j < 569 then (if j = 484 then 0x80398ffd87481678f1c1e85757127853555 else 0) else (if j < 697 then (if j = 569 then 0x800017da5b9f15ea59387366796929f048d else 0) else (if j = 697 then 0x8000160f1454e246e23294de2769be3fb3b else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 0 16 := by
  exact cached_segment 328 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 16 16 := by
  exact cached_segment 328 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 32 16 := by
  exact cached_segment 328 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 48 16 := by
  exact cached_segment 328 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 64 16 := by
  exact cached_segment 328 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 80 16 := by
  exact cached_segment 328 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 96 16 := by
  exact cached_segment 328 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 112 16 := by
  exact cached_segment 328 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 128 16 := by
  exact cached_segment 328 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 144 16 := by
  exact cached_segment 328 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 160 16 := by
  exact cached_segment 328 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 176 16 := by
  exact cached_segment 328 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 192 16 := by
  exact cached_segment 328 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 208 16 := by
  exact cached_segment 328 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 224 16 := by
  exact cached_segment 328 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 240 16 := by
  exact cached_segment 328 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 256 16 := by
  exact cached_segment 328 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 272 16 := by
  exact cached_segment 328 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 288 16 := by
  exact cached_segment 328 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 304 16 := by
  exact cached_segment 328 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 320 16 := by
  exact cached_segment 328 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 336 16 := by
  exact cached_segment 328 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 352 16 := by
  exact cached_segment 328 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 368 16 := by
  exact cached_segment 328 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 384 16 := by
  exact cached_segment 328 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 400 16 := by
  exact cached_segment 328 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 416 16 := by
  exact cached_segment 328 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 432 16 := by
  exact cached_segment 328 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 328 oHint uHint (328+k)) 448 7 := by
  exact cached_segment 328 oHint uHint 448 7 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 328 329 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row328

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
