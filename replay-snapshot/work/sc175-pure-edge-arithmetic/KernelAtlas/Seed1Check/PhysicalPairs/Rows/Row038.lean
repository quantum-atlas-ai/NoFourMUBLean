import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row038

private def oHint (j : Nat) : Nat := (if j < 619 then (if j < 464 then (if j < 459 then (if j < 440 then (if j < 85 then (if j = 83 then 0xb62d91ebff053b48618c31b33bc8d4c8d0b else 0) else (if j = 85 then 0xb5f0719bff05fe08956023751becb2d5d0b else 0)) else (if j < 458 then (if j = 440 then 0xbb9e824b1895e014f6c479fa472a01006a3 else 0) else (if j = 458 then 0xbe235bd19406a78be5fea3ee47a4019ca31 else 0))) else (if j < 461 then (if j < 460 then (if j = 459 then 0xbfa24bc9af0d25cbcdeda4ae17c8019ee1c else 0) else (if j = 460 then 0xbb643b05c407e76ac6469aee97e8019d63b else 0)) else (if j < 462 then (if j = 461 then 0xbd253be9a111a69ad2149daf8784019ae44 else 0) else (if j < 463 then (if j = 462 then 0xbda2cb01a603284bfa1da5ecc814019f618 else 0) else (if j = 463 then 0xbf639b81a410e6ab7604a52db7ec019ea19 else 0))))) else (if j < 576 then (if j < 508 then (if j < 465 then (if j = 464 then 0xbb238b11b101e84b463f9e2dd7e8019ee36 else 0) else (if j = 465 then 0xbae4bad1a106695b064c9f2d5804019ea33 else 0)) else (if j < 509 then (if j = 508 then 0xbea33ba5b305e74b820ba1ae47d0019ba31 else 0) else (if j < 575 then (if j = 509 then 0xb9237afda600698b3a449d6d07f0149c63a else 0) else (if j = 575 then 0x2713a6a879f95908964433472b215effeae else 0)))) else (if j < 578 then (if j < 577 then (if j = 576 then 0x2c9325d8bff41b0985ea3d06ab2173ffe76 else 0) else (if j = 577 then 0x3852f6e091e9dae9620c3a8afaf949ffe70 else 0)) else (if j < 581 then (if j = 578 then 0x3551c72c8cf259e8124134c8fbad3effe87 else 0) else (if j < 582 then (if j = 581 then 0x3651c658baeadbb999e53a891b5d63ffe59 else 0) else (if j = 582 then 0x3d11378871e718a8d654328bfb8d36ffe6e else 0)))))) else (if j < 628 then (if j < 623 then (if j < 621 then (if j < 620 then (if j = 619 then 0xbbeb0071fda96cb7e65a5fb88946040069f else 0) else (if j = 620 then 0xbeaab05ddcaeaf77ce41607759da0f00680 else 0)) else (if j < 622 then (if j = 621 then 0xbdacf0e1e4b52d375e3e5a7a291205006a5 else 0) else (if j = 622 then 0xb6ec5061eaa46c98167e6337d8961c006b1 else 0))) else (if j < 625 then (if j < 624 then (if j = 623 then 0xb6ac600a09a02ac85a906337e8b202006c4 else 0) else (if j = 624 then 0xb82ac07dd4a06e485e7063f62966290068b else 0)) else (if j < 626 then (if j = 625 then 0xb4ab9011ce9ced68da8f66b5390a26006a9 else 0) else (if j < 627 then (if j = 626 then 0xb9ed80c9bbaface8065d5e77e91e18006a4 else 0) else (if j = 627 then 0xb8acb0fdbbab6dc7de635ff7890e3100691 else 0))))) else (if j < 647 then (if j < 630 then (if j < 629 then (if j = 628 then 0xb16e20d1d9a0a9b8769861b7b82e17006d9 else 0) else (if j = 629 then 0xb36bf09dc29e6d28868e65f5a8ca3d0069e else 0)) else (if j < 632 then (if j = 630 then 0xbe2d72864c97a834aee753b8fa11d8006c0 else 0) else (if j < 646 then (if j = 632 then 0xbb6b008613a1688782be6034da421900686 else 0) else (if j = 646 then 0x2c10e6ac4cf2da291a563208db2d55ffe9e else 0)))) else (if j < 650 then (if j < 649 then (if j = 647 then 0x3a525600c4e8dc9a45bf430a0aed58ffe4f else 0) else (if j = 649 then 0x4510b5c8f8e31dbae578458a8b754dffe22 else 0)) else (if j < 651 then (if j = 650 then 0x3cd026dc72e85b199e1f380bab4d3effe66 else 0) else (if j < 654 then (if j = 651 then 0x394ec71c6af118a8726831498c0933ffe81 else 0) else (if j = 654 then 0x3c8e7634b6eddb5995ee39c8abfd4cffe53 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 375 then (if j < 154 then (if j < 117 then (if j < 76 then (if j < 71 then (if j < 70 then (if j = 67 then 0x80001a4e80595c4781e56ca848158f8da01 else 0) else (if j = 70 then 0x8000159a739e5209423c5d685865818c23b else 0)) else (if j < 72 then (if j = 71 then 0x800013a6d79ccca9da8d54a908a14b93a5b else 0) else (if j < 75 then (if j = 72 then 0x80001b2a803f5f4729fd706788058090605 else 0) else (if j = 75 then 0x800019e69d5b1c065a286b67a84d6f90e13 else 0)))) else (if j < 113 then (if j < 78 then (if j = 76 then 0x8000173e7373d9d7ea5763e6b8616a90e40 else 0) else (if j = 78 then 0x80001482cf7e5359927f53e6a90917a066d else 0)) else (if j < 114 then (if j = 113 then 0x80001765be955eb67a888c2468a6146d98e else 0) else (if j < 115 then (if j = 114 then 0x800017d1ef9fe515120790a48922376555e else 0) else (if j = 115 then 0x80001961dfb59e549deb98a508be5e53170 else 0))))) else (if j < 127 then (if j < 122 then (if j < 118 then (if j = 117 then 0x8000181de5a85b05ca4f91a5288a3d5dd8c else 0) else (if j = 118 then 0x8000185de99c1d359657936528663164581 else 0)) else (if j < 124 then (if j = 122 then 0x80001825ab8761e6c65c8de438ce0371585 else 0) else (if j < 126 then (if j = 124 then 0x80001805f79c20463207902518ea296357b else 0) else (if j = 126 then 0x800018f5de9924a551e4952499062d64163 else 0)))) else (if j < 143 then (if j < 142 then (if j = 127 then 0x800018261a98e2255602926558ce3065168 else 0) else (if j = 142 then 0x800019615c6feb06ae2aa11954ee8f8b5ed else 0)) else (if j < 151 then (if j = 143 then 0x8000195d506569e7524ba19984be9c869f9 else 0) else (if j < 153 then (if j = 151 then 0x80001a21146829875651a419248a9089604 else 0) else (if j = 153 then 0x800019723b8dd52915a09f24a7860281950 else 0)))))) else (if j < 232 then (if j < 200 then (if j < 172 then (if j < 156 then (if j = 154 then 0x80001a0230879378f9c2a424677e0281d42 else 0) else (if j = 156 then 0x80001a8dd48953f7ce36a423080dec85936 else 0)) else (if j < 197 then (if j = 172 then 0x803b0ffe511929d26e0d52a10ac1dcb115c else 0) else (if j < 199 then (if j = 197 then 0x800018218078eef6e1e29dd9952695911cd else 0) else (if j = 199 then 0x80001819906dac77f1e79dd9d51a9a8e1d5 else 0)))) else (if j < 204 then (if j < 201 then (if j = 200 then 0x800018f5406cee473a15a15934a2a98c1e5 else 0) else (if j = 201 then 0x800019298f6068d7fa14a0d9651692891ec else 0)) else (if j < 205 then (if j = 204 then 0x8000198d3a5aa8487a54a219c49a9985206 else 0) else (if j < 231 then (if j = 205 then 0x800019b968672797be1ea19964fe838a9f7 else 0) else (if j = 231 then 0x803585b9ff3678d8e5f38a9d73e7ff3f606 else 0))))) else (if j < 328 then (if j < 318 then (if j < 259 then (if j = 232 then 0x8035a619f64277d86de3885e23b7ff3ee11 else 0) else (if j = 259 then 0x80001d54fb6063559e8a9cda660e3d74654 else 0)) else (if j < 319 then (if j = 318 then 0x8003d3429e860a7ffdd654a178c138ce9f6 else 0) else (if j < 324 then (if j = 319 then 0x8003040ec277c6effdf35121b8893bd25fb else 0) else (if j = 324 then 0x8000138e7e82cc3e1a4c54a1d87938cfdfe else 0)))) else (if j < 372 then (if j < 330 then (if j = 328 then 0x800015027d80892d8e4d5521d85d4ecc1fc else 0) else (if j < 357 then (if j = 330 then 0x8008038e8b84c8fffdf256a0789d48cd5fc else 0) else (if j = 357 then 0x800018de9d9a9c5908b9972509158c52630 else 0))) else (if j < 373 then (if j = 372 then 0x800019267f946187c0db9763e911855aa2a else 0) else (if j < 374 then (if j = 373 then 0x800019a65b9b5c0669739ae339419854626 else 0) else (if j = 374 then 0x8000182ea28ddfe8fcda93e4a8ed8b59232 else 0))))))) else (if j < 519 then (if j < 450 then (if j < 418 then (if j < 385 then (if j < 384 then (if j = 375 then 0x800019d27f961cf635589c23b9199155224 else 0) else (if j = 384 then 0x80001ae66a5b216691a3b02985ca026bd81 else 0)) else (if j < 386 then (if j = 385 then 0x80001b5e9f5b9db6319fb62a4589f96b974 else 0) else (if j < 417 then (if j = 386 then 0x80001aaa8a5d5d67459cb1aa35860769184 else 0) else (if j = 417 then 0x8000145a8b7ac9ad628354a218194acf602 else 0)))) else (if j < 441 then (if j < 419 then (if j = 418 then 0x800013aeb074c51f925f49a0888517e2e12 else 0) else (if j = 419 then 0x800013d66c8288be7e6b51a0e86137d6e06 else 0)) else (if j < 442 then (if j = 441 then 0x800018da6f94dcd8d10596a428f99556a30 else 0) else (if j < 449 then (if j = 442 then 0x8000192a709dd547759c9924092da15062b else 0) else (if j = 449 then 0x80001ace4e9bd6c2fe66a4610961af51616 else 0))))) else (if j < 455 then (if j < 452 then (if j < 451 then (if j = 450 then 0x800019b26695d8069db09c637909a252e27 else 0) else (if j = 451 then 0x800019f2449c16a51e1f9e22094dab52e20 else 0)) else (if j < 453 then (if j = 452 then 0x80001a2a4a939df591999de289219957221 else 0) else (if j < 454 then (if j = 453 then 0x80001a0e54959d845de49ca1e939a25821e else 0) else (if j = 454 then 0x80001a5a729a94840645a0e2892dac50a1c else 0)))) else (if j < 470 then (if j < 466 then (if j = 455 then 0x80001a72599c4ff3caaaa420f93dbe4fe19 else 0) else (if j < 469 then (if j = 466 then 0x80001ace94651d85c1c9b06a159e046ad81 else 0) else (if j = 469 then 0x80001ad2a36d1846b1b1b469e57a006a581 else 0))) else (if j < 513 then (if j = 470 then 0x80001a769c631936edd9b16a156a096918a else 0) else (if j < 515 then (if j = 513 then 0x800016de6a5372f601df91a673a3672ea46 else 0) else (if j = 515 then 0x800017365c55738581e590a633a36b30642 else 0)))))) else (if j < 641 then (if j < 636 then (if j < 593 then (if j < 574 then (if j = 519 then 0x8000180e415b6cf4aa5190e5f4333337244 else 0) else (if j = 574 then 0x803ff8638c718b269e38ae91a4ef6f4925c else 0)) else (if j < 596 then (if j = 593 then 0x80043426ab72711da801892453b35440246 else 0) else (if j < 598 then (if j = 596 then 0x800016e259627595a99e90a5d3976633644 else 0) else (if j = 598 then 0x800017324051b1053e498f65e3d75d30652 else 0)))) else (if j < 638 then (if j < 637 then (if j = 636 then 0x800018864f9b27648d8d81e5197e7a6bd21 else 0) else (if j = 637 then 0x8000190e35a4e454a58a82a4b9b67569922 else 0)) else (if j < 639 then (if j = 638 then 0x800018a6908fa9053d2d7b26193a7070d37 else 0) else (if j < 640 then (if j = 639 then 0x8000181a628b69c5896d7e65693e706e53b else 0) else (if j = 640 then 0x800018fe41966455f9688025295e696b540 else 0))))) else (if j < 670 then (if j < 643 then (if j < 642 then (if j = 641 then 0x8000183a0d9a65c581bf83e489867367d34 else 0) else (if j = 642 then 0x800018d2079e63c4e1d987a4797e7467d25 else 0)) else (if j < 644 then (if j = 643 then 0x800018e1e7a3224565da86e419ae6f65132 else 0) else (if j < 645 then (if j = 644 then 0x80001951e5a82064c5f48aa409a26d65d24 else 0) else (if j = 645 then 0x800019225496e5a4cd8081e5195e6d6e52c else 0)))) else (if j < 707 then (if j < 671 then (if j = 670 then 0x803ffd2a047921f34ddad25c277999691dc else 0) else (if j < 703 then (if j = 671 then 0x803ffbb21258edd3f1c4c69c383d4d77dec else 0) else (if j = 703 then 0x803fe0067ea7d58887696ba9c629444afbb else 0))) else (if j < 708 then (if j = 707 then 0x800018323ea4a5f439b78224e9c2756ad17 else 0) else (if j < 709 then (if j = 708 then 0x800018e5fdab5f44fdee8563f9e65e68d2c else 0) else (if j = 709 then 0x800017f5f5a42395020485a459b67066d28 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 38 oHint uHint (38+k)) 736 9 := by
  decide +kernel


theorem checked : Rows 38 39 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row038

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
