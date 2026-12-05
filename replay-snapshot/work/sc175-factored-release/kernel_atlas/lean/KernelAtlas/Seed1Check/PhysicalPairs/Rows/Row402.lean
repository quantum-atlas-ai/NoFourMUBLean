import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row402

private def oHint (j : Nat) : Nat := (if j < 692 then (if j < 688 then (if j < 634 then (if j = 633 then 0x1e9717fd7c9a157327eda11def98fb006a6 else 0) else (if j < 635 then (if j = 634 then 0x1f55b89d7e9316d243ffacdbef68f004e9a else 0) else (if j = 635 then 0x22d398798c93d73257eda29bbffcd1042c3 else 0))) else (if j < 690 then (if j = 688 then 0x3452d795a79dd92287bb98192ffcf416aad else 0) else (if j < 691 then (if j = 690 then 0x2d13f691b2a75553bbbf8e1c1ffd1b086ba else 0) else (if j = 691 then 0x219327b5ac9a14c2bbf6a1dc4fa104006b1 else 0)))) else (if j < 697 then (if j < 694 then (if j = 692 then 0x399235b1c6ad948463ac875a0ffd370bece else 0) else (if j < 696 then (if j = 694 then 0x3f9186b9bfa6d9432f8e8b989ffd031e2bf else 0) else (if j = 696 then 0x2f51070dc9a09682e7c3941aaffcfe0bec7 else 0))) else (if j < 702 then (if j < 699 then (if j = 697 then 0x2bd1b7199a9ed4b383e99ada7ffcfc00add else 0) else (if j = 699 then 0x39cfe6a5c0a1d7039bad8c99cffcfb0eeec else 0)) else (if j < 703 then (if j = 702 then 0x420f05e5e0ad96f3ab8e85d89ffd17176de else 0) else (if j = 703 then 0x4d9034d1cebcd744cb5f7897dffd331deee else 0)))))

private def uHint (j : Nat) : Nat := (if j < 549 then (if j < 531 then (if j < 457 then (if j < 445 then (if j < 444 then (if j = 443 then 0x800019257576e607c2186521d7a28a815d9 else 0) else (if j = 444 then 0x80001949798962d7f9e861a3976692825cf else 0)) else (if j < 446 then (if j = 445 then 0x800019a5927d21a766206823c72685819d2 else 0) else (if j < 447 then (if j = 446 then 0x800018e93183a508761e5ba237c28a839e6 else 0) else (if j = 447 then 0x80001971a876228829f469a3172e7f851ce else 0)))) else (if j < 504 then (if j < 503 then (if j = 457 then 0x800018858e8862277e3261a3372e9682ddc else 0) else (if j = 503 then 0x800018e1266de8f856495f60280e80829f3 else 0)) else (if j < 505 then (if j = 504 then 0x8000191d686e24c8a22763a1978e77865e6 else 0) else (if j < 506 then (if j = 505 then 0x800017dd3f80675842475aa0a7da9583df2 else 0) else (if j = 506 then 0x800018718d75a5b73a5865a1476e8d81de8 else 0))))) else (if j < 541 then (if j < 533 then (if j < 532 then (if j = 531 then 0x8000154e9559e0c99e404be607e1e38ca61 else 0) else (if j = 532 then 0x8000162a4f582368a66849661796038926f else 0)) else (if j < 537 then (if j = 533 then 0x800014ce81572119fa634a257805d58e270 else 0) else (if j < 540 then (if j = 537 then 0x80001a39b966dd974e755b20e919f182a4b else 0) else (if j = 540 then 0x8000196dd47261369a505ddf6925f081e57 else 0)))) else (if j < 546 then (if j < 543 then (if j = 541 then 0x800019216668a307c2925ea128460b86245 else 0) else (if j < 545 then (if j = 543 then 0x800016a23349e378da9143a5e7be078967b else 0) else (if j = 545 then 0x800016fdfc55e577fa98476587761986e7e else 0))) else (if j < 547 then (if j = 546 then 0x800016c6515b61f8ae474a65b7ae058aa62 else 0) else (if j < 548 then (if j = 547 then 0x800017823856a217c27e47a6475e1787676 else 0) else (if j = 548 then 0x80001821f95563572aaa46e5d73e2385687 else 0)))))) else (if j < 631 then (if j < 557 then (if j < 551 then (if j < 550 then (if j = 549 then 0x800016ba1b64a368026e4d65576e0988274 else 0) else (if j = 550 then 0x800016524c58e048ee7e48a587b9f28aa7d else 0)) else (if j < 552 then (if j = 551 then 0x8000179e57581de852714865c79e0589a72 else 0) else (if j < 553 then (if j = 552 then 0x800018061b47e1a7feab41a637861b87682 else 0) else (if j = 553 then 0x8000184a0b569f67caa24825576e1188285 else 0)))) else (if j < 592 then (if j < 575 then (if j = 557 then 0x8000182a065d20a7b6875461885e0984669 else 0) else (if j < 576 then (if j = 575 then 0x8000185a4a7b15a75a8293e6681d7567a2c else 0) else (if j = 576 then 0x800017fe59811518164a90e6085d7963a3a else 0))) else (if j < 593 then (if j = 592 then 0x8036d5918b9f001ee2d750e9571e939b15a else 0) else (if j < 630 then (if j = 593 then 0x803a75e994a5801ff25944a9b7babb92956 else 0) else (if j = 630 then 0x803ffa248e6a623aa66690f544dae33c55e else 0))))) else (if j < 645 then (if j < 636 then (if j < 632 then (if j = 631 then 0x803ffa9cae5aa26c1a0b89f485c6be37982 else 0) else (if j = 632 then 0x803ff8087675e05d92319474a4ab0c37158 else 0)) else (if j < 638 then (if j = 636 then 0x80001915877e5df9f1dc925b297d708a20c else 0) else (if j < 639 then (if j = 638 then 0x80001939c96b23aa955b8e5a99b18c88e03 else 0) else (if j = 639 then 0x800018d5aa67e59aa57c8b1a89c5818b60d else 0)))) else (if j < 710 then (if j < 658 then (if j = 645 then 0x800019e58c761aca2deb995ac9456f89609 else 0) else (if j < 707 then (if j = 658 then 0x80001631fa794e0c06ad9fe2b77d636ba5c else 0) else (if j = 707 then 0x800018916d9198999239955b394d628c210 else 0))) else (if j < 719 then (if j = 710 then 0x8000192532994f1912e8ad58787d3093625 else 0) else (if j < 761 then (if j = 719 then 0x80001ba887656527e2b6939845362b9b249 else 0) else (if j = 761 then 0x8037177fc174d65a94887f3ff472206114c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 402 oHint uHint (402+k)) 368 13 := by
  decide +kernel


theorem checked : Rows 402 403 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row402

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
