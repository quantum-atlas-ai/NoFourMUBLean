import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row333

private def oHint (j : Nat) : Nat := (if j < 583 then (if j < 469 then (if j < 388 then (if j < 386 then (if j < 385 then (if j = 384 then 0x38b6d3740e9dde0ffecf62c4dfe5608baaf else 0) else (if j = 385 then 0x383603ec219f1c8ffeb25c83fff1858aab0 else 0)) else (if j < 387 then (if j = 386 then 0x3534132c6a951c4ffec56a837f6d788baac else 0) else (if j = 387 then 0x3533c3ec559b9b9ffe9c6583afc9808ea91 else 0))) else (if j < 466 then (if j < 421 then (if j = 388 then 0x327633880a99decffed367446fa162876c4 else 0) else (if j = 421 then 0x7bb0593af536d8c7e25594e614acb85b3ff else 0)) else (if j < 467 then (if j = 466 then 0x3332e364509f9b5fe6bd66c39ffd968269a else 0) else (if j < 468 then (if j = 467 then 0x2e750360049f5e1fe2de63437ffd857aadc else 0) else (if j = 468 then 0x3273e3fc06a29e1f82c065459ffd7480aaa else 0))))) else (if j < 474 then (if j < 471 then (if j < 470 then (if j = 469 then 0x2ff2b3f839a01befbead62836ffd9c802b1 else 0) else (if j = 470 then 0x2e31a3087c961b2ffecc6b41ef95a87e6bb else 0)) else (if j < 472 then (if j = 471 then 0x2eafe35095981a5ffea66f024fada884e86 else 0) else (if j < 473 then (if j = 472 then 0x2a34d3cc099c1deffec864c29ff97382ad8 else 0) else (if j = 473 then 0x2d3372b03a9b1dbffee57003bfc5677fabc else 0)))) else (if j < 476 then (if j < 475 then (if j = 474 then 0x2ab193b04d9c9c4fd2af6d02effd77852a1 else 0) else (if j = 475 then 0x27b0926477979c5ffee173c1afdd7c7eab7 else 0)) else (if j < 580 then (if j = 476 then 0x29b113383ea0dcdf62dd6ac35ffd8975acf else 0) else (if j < 582 then (if j = 580 then 0x6f04bdc54251023ffdd9df1006dc3eff19f else 0) else (if j = 582 then 0x78480cc1725a453ffd97d913f61480ed9ab else 0)))))) else (if j < 659 then (if j < 653 then (if j < 650 then (if j < 646 then (if j = 583 then 0x7546bda5615e401fa9c5d3d0b67c5ff99ce else 0) else (if j = 646 then 0x6fc3bdc8fa5ac7dfd1abe591162001f9df5 else 0)) else (if j < 651 then (if j = 650 then 0x7c46ad51365ac7ef79a3d493762420ffdd9 else 0) else (if j < 652 then (if j = 651 then 0x8246ecd16e5986effd82d455a59c79f69a3 else 0) else (if j = 652 then 0x7d856cf55a5106effdaed814763c6ffc173 else 0)))) else (if j < 655 then (if j < 654 then (if j = 653 then 0x8488acc18759c3dffd9acb1516246efe99a else 0) else (if j = 654 then 0x8086fd7d5b6204ff3996cc9325e445ffdea else 0)) else (if j < 656 then (if j = 655 then 0x80c95d59716540df31bfc152968053ffdeb else 0) else (if j < 657 then (if j = 656 then 0x8b8a1c99935f038fb19dbdd5f62484ffda6 else 0) else (if j = 657 then 0x8f0b8c559b65441ffd70bd5745b879fc1c7 else 0))))) else (if j < 664 then (if j < 661 then (if j < 660 then (if j = 659 then 0x7d3a20c4e49fddcb17d520988ffdae975e7 else 0) else (if j = 660 then 0x797b1074eaa45c8ac3f920962ffd8b93241 else 0)) else (if j < 662 then (if j = 661 then 0x793b2044e8a29e0ae7ed23186ffd7893626 else 0) else (if j < 663 then (if j = 662 then 0x7bb9319ce69b9c9a93e31b99cffdbc8f9f8 else 0) else (if j = 663 then 0x7fbb00d0e8995f0b47c81bd8fffda4a0dd7 else 0)))) else (if j < 666 then (if j < 665 then (if j = 664 then 0x7aba2148dd9edbca97ff1bd87ffda18ea2b else 0) else (if j = 665 then 0x7437c16106a51b8a0be024586ffdc085a0f else 0)) else (if j < 668 then (if j = 666 then 0x777990ed10a0dc7a47e41f171ffdc091e08 else 0) else (if j < 669 then (if j = 668 then 0x733930351fa95d6a63cb29964ffda28e218 else 0) else (if j = 669 then 0x777a906d0a9f5ecabbcf22d8fffd8495609 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 556 then (if j < 365 then (if j < 345 then (if j < 342 then (if j < 340 then (if j = 338 then 0x803ff6e67e67a2daf9318793584081a179d else 0) else (if j < 341 then (if j = 340 then 0x803ff856d15a5d6ad91488115850afa1787 else 0) else (if j = 341 then 0x803ff666205fe5ebb56f8b1368cc64a138d else 0))) else (if j < 343 then (if j = 342 then 0x803ff7be6944a26c095d8ad1f8c8979af8a else 0) else (if j < 344 then (if j = 343 then 0x803ff6b2ae5add9bbd6290d1c884a09ab7c else 0) else (if j = 344 then 0x803ff8067a50211b39578352d844b696bac else 0)))) else (if j < 361 then (if j < 346 then (if j = 345 then 0x803ff6f2f15a9e1bc1058bd27818a59a39b else 0) else (if j < 360 then (if j = 346 then 0x803ff7ea8e47dc9b959d8b11b884d88f78a else 0) else (if j = 360 then 0x80001622b39a931a997866645a38bcc6dba else 0))) else (if j < 363 then (if j < 362 then (if j = 361 then 0x8000171a7498127a3da763a3ca28c8c85c2 else 0) else (if j = 362 then 0x8000161e729fd6aa6d7866a38a50afca9bf else 0)) else (if j < 364 then (if j = 363 then 0x800014e6ad9e570afd6669241a40adca5b2 else 0) else (if j = 364 then 0x800016b64c9e565999bd63a3ca28ccc59ca else 0))))) else (if j < 538 then (if j < 371 then (if j < 366 then (if j = 365 then 0x8000162675991629c1c364a49a04d5c35c2 else 0) else (if j < 368 then (if j = 366 then 0x80001686879614baf96a68a34a30b3cc9b7 else 0) else (if j = 368 then 0x800015ae7998d5da95ae66241a1cc4ca9b1 else 0))) else (if j < 536 then (if j < 422 then (if j = 371 then 0x800015be37a319a9edb165e3aa30bdc91c1 else 0) else (if j = 422 then 0x803ff7a5f44ae55b8db685d398bca393f99 else 0)) else (if j < 537 then (if j = 536 then 0x8000161674c1114801ed971929e07c7fb23 else 0) else (if j = 537 then 0x803ffbc22d551494d3133e688908bcee1cf else 0)))) else (if j < 541 then (if j < 539 then (if j = 538 then 0x803ffa5dfb495d04e34242a82948a2f29be else 0) else (if j < 540 then (if j = 539 then 0x803ffacdbe66dc74531a452878f082f39e1 else 0) else (if j = 540 then 0x803ffb2a275fdad3f2e9432698c4a4f69e1 else 0))) else (if j < 554 then (if j < 542 then (if j = 541 then 0x803ff9a586585f65875947a8f94c8ff25b1 else 0) else (if j = 542 then 0x803ff931ee5c62945b174626a93876f79e3 else 0)) else (if j < 555 then (if j = 554 then 0x803ffa4e604798e57f043d27795cc1ed9cd else 0) else (if j = 555 then 0x803ffa9a6e5a18e4e2bf3ee5f900bff15e7 else 0)))))) else (if j < 753 then (if j < 569 then (if j < 559 then (if j < 557 then (if j = 556 then 0x803ff87a0246a1f5ab3f4327a9b088f0dcb else 0) else (if j < 558 then (if j = 557 then 0x803ff9ea204a1c85971245263910cef69a4 else 0) else (if j = 558 then 0x803ff956245f2054bad945e549009af85e1 else 0))) else (if j < 561 then (if j < 560 then (if j = 559 then 0x803ff7f1fa4f2306131a48a5d958a9f65b0 else 0) else (if j = 560 then 0x803ff89a65435e4646f440a62998bfed1ca else 0)) else (if j < 568 then (if j = 561 then 0x803ff995f354db86131a42683960aeed5bf else 0) else (if j = 568 then 0x80372605c4ffe1a5cd3167985e599a76dd1 else 0)))) else (if j < 630 then (if j < 571 then (if j = 569 then 0x803806bd8affdf35c16767987e9dae759af else 0) else (if j < 573 then (if j = 571 then 0x8036c6a183ffe1e58d5869193e11907adc9 else 0) else (if j = 573 then 0x8037a76177ffe224a96966d83e559e7cdbc else 0))) else (if j < 632 then (if j < 631 then (if j = 630 then 0x800016c5e25fb1a562805b2406031d8f17a else 0) else (if j = 631 then 0x80001871d137b73769ec5964260f1f9256d else 0)) else (if j < 752 then (if j = 632 then 0x8000146df76eeb77b28e5be496232f8c161 else 0) else (if j = 752 then 0x800014aa0a89a53d70fa519a99adf6df935 else 0))))) else (if j < 762 then (if j < 756 then (if j < 754 then (if j = 753 then 0x80001506158a650df8b64dda89b5eee2d3e else 0) else (if j < 755 then (if j = 754 then 0x800013ea358722ce68f24fdac9b9dde5538 else 0) else (if j = 755 then 0x8000148e2d83638e1ce74f1a99bde8e6d2b else 0))) else (if j < 760 then (if j < 757 then (if j = 756 then 0x800014163e7d22de490e51db099de2e3537 else 0) else (if j = 757 then 0x8000154a2b91a24c94f753dc39b1f2d3d45 else 0)) else (if j < 761 then (if j = 760 then 0x8000141e357764afb4b54a9999b5daf2131 else 0) else (if j = 761 then 0x800015264087e26e28ab4e1b59a9dde114b else 0)))) else (if j < 778 then (if j < 766 then (if j = 762 then 0x80001432477ae10f74d94cdad995d4eb53e else 0) else (if j < 767 then (if j = 766 then 0x800017e142792036ab3662d60a4df6c0188 else 0) else (if j = 767 then 0x800017896082a2a61b0663d63a3600ba994 else 0))) else (if j < 781 then (if j < 780 then (if j = 778 then 0x800017e92d76a085c7876114ca69f6c2594 else 0) else (if j = 780 then 0x800017b13e87a1e5374e6254ba7dffbb59f else 0)) else (if j < 782 then (if j = 781 then 0x800018a929861e061b2f65950a8a0bb5d93 else 0) else (if j = 782 then 0x8000188d3892df958aff66d4eaa610af99f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 0 16 := by
  exact cached_segment 333 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 16 16 := by
  exact cached_segment 333 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 32 16 := by
  exact cached_segment 333 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 48 16 := by
  exact cached_segment 333 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 64 16 := by
  exact cached_segment 333 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 80 16 := by
  exact cached_segment 333 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 96 16 := by
  exact cached_segment 333 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 112 16 := by
  exact cached_segment 333 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 128 16 := by
  exact cached_segment 333 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 144 16 := by
  exact cached_segment 333 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 160 16 := by
  exact cached_segment 333 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 176 16 := by
  exact cached_segment 333 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 192 16 := by
  exact cached_segment 333 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 208 16 := by
  exact cached_segment 333 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 224 16 := by
  exact cached_segment 333 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 240 16 := by
  exact cached_segment 333 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 256 16 := by
  exact cached_segment 333 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 272 16 := by
  exact cached_segment 333 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 288 16 := by
  exact cached_segment 333 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 304 16 := by
  exact cached_segment 333 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 320 16 := by
  exact cached_segment 333 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 336 16 := by
  exact cached_segment 333 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 352 16 := by
  exact cached_segment 333 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 368 16 := by
  exact cached_segment 333 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 384 16 := by
  exact cached_segment 333 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 400 16 := by
  exact cached_segment 333 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 416 16 := by
  exact cached_segment 333 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 432 16 := by
  exact cached_segment 333 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 333 oHint uHint (333+k)) 448 2 := by
  exact cached_segment 333 oHint uHint 448 2 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 333 334 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row333

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
