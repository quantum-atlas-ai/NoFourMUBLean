import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row280

private def oHint (j : Nat) : Nat := (if j < 586 then (if j < 511 then (if j < 464 then (if j < 460 then (if j < 459 then (if j = 458 then 0x78f3f5447ca5d7cffe1a73cbce3226885a4 else 0) else (if j = 459 then 0x7fb3655cb8a316dffdf37b4a4e424884988 else 0)) else (if j < 461 then (if j = 460 then 0x7d74152c9aa0d86ffe0d81099e5a5c79190 else 0) else (if j < 463 then (if j = 461 then 0x7774059068a7d8bffe05788b2e8e3b7dd9b else 0) else (if j = 463 then 0x7db3a5c89fa5959ffdfa7d0a2e726d7a97a else 0)))) else (if j < 508 then (if j < 465 then (if j = 464 then 0x7b73b4e09ca0984ffe207e8aee1a437e19b else 0) else (if j = 465 then 0x7973d5507fa3574ffe26804ace426a73591 else 0)) else (if j < 509 then (if j = 508 then 0x7e33e5988fa1574ffe0c7aca3e2e547e59c else 0) else (if j < 510 then (if j = 509 then 0x79f3f5346f9e590ffe347e0b3dea50775b2 else 0) else (if j = 510 then 0x71f7d6c852b3166ffdc57886ef4a2a721ee else 0))))) else (if j < 516 then (if j < 513 then (if j < 512 then (if j = 511 then 0xc0eb7bc9986acd8ffcf1b6d5d71471f6db5 else 0) else (if j = 512 then 0xc0ad0c65816bcc4fa107b4d4976020ffde7 else 0)) else (if j < 514 then (if j = 513 then 0xc62bfbdd94634f9ffcedbd95c7047cfd979 else 0) else (if j < 515 then (if j = 514 then 0xc8ecfbf18560110ffceec5d586e0aef6950 else 0) else (if j = 515 then 0xc72d8be97b614f6ffd0ecb5517048bef976 else 0)))) else (if j < 519 then (if j < 517 then (if j = 516 then 0xc3ed5c217c5f4fff4d28be1617383dffd99 else 0) else (if j < 518 then (if j = 517 then 0xc52d4bf17965902ffcf0c81666b857f599c else 0) else (if j = 518 then 0xc56e2c5573670e2ffcf8c3d536e03df91c1 else 0))) else (if j < 584 then (if j = 519 then 0xc76dfbb1705f913ffd13d29546f4cce4547 else 0) else (if j < 585 then (if j = 584 then 0xae281a45b87d0e2ffcdea057e76cc9dfdde else 0) else (if j = 585 then 0xbc6a2b25ae6b915fecc6a957473075ffda6 else 0)))))) else (if j < 597 then (if j < 591 then (if j < 588 then (if j < 587 then (if j = 586 then 0xbb6a4b61a0714d7ffce7af17072463f8dc3 else 0) else (if j = 587 then 0xaca7ea71a583883ffd289fd87764c2ddde6 else 0)) else (if j < 589 then (if j = 588 then 0xbaababe184724bcfd104ad16076c20ffdee else 0) else (if j < 590 then (if j = 589 then 0xc0eabb89a46913afe89eb11726d489ffd8b else 0) else (if j = 590 then 0xc12b8b9d916b126ffcb2b898069c5eff59b else 0)))) else (if j < 594 then (if j < 592 then (if j = 591 then 0xc12ccc117b6b8effe8e5bad6a6e027ffdca else 0) else (if j < 593 then (if j = 592 then 0xbd2a4ba1a967160eb4c2ab59269875ffda6 else 0) else (if j = 593 then 0xbaeb9be58c778e8ffcb0ac16370833fddff else 0))) else (if j < 595 then (if j = 594 then 0xbdeb2b959a60141e9917b098d6fc6fffd82 else 0) else (if j < 596 then (if j = 595 then 0xc36bbbb98f64145f88c9bc1866907bffd6c else 0) else (if j = 596 then 0xc3ec7bc58b66918ffcd1c016f69c86f598c else 0))))) else (if j < 643 then (if j < 637 then (if j < 598 then (if j = 597 then 0xc2adabed7b5e535f1913bc1826c858ffd81 else 0) else (if j = 598 then 0xc96e7c09705612ff9121c8d726e889ffd28 else 0)) else (if j < 641 then (if j = 637 then 0x3fd01234e8c193b8cbff34d86f09da6ea69 else 0) else (if j < 642 then (if j = 641 then 0x3f4dc180c0c655a957ff36987f19d57464d else 0) else (if j = 642 then 0x418da228c6c1d47923ff30186ec5c576a82 else 0)))) else (if j < 708 then (if j < 644 then (if j = 643 then 0x420dc1f4c4bdd5b94fff31d9af05ee77a2a else 0) else (if j < 707 then (if j = 644 then 0x444dc290cdb8d4d913ff2c59beade378e5b else 0) else (if j = 707 then 0x438cb0bcf9c6d718cfff37d65f35a97927c else 0))) else (if j < 709 then (if j = 708 then 0x480b0154e9bbd6c92fff2d987f49f77f617 else 0) else (if j < 710 then (if j = 709 then 0x464a606cd7c319195bff3597cf31c381636 else 0) else (if j = 710 then 0x3f4622a51bb95658ff9a20975ffdeb8262c else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 546 then (if j < 475 then (if j < 440 then (if j < 360 then (if j < 345 then (if j = 295 then 0x80001b5d8270af055d9ba118976a0c79e2a else 0) else (if j = 345 then 0x80001622a1a4555abd326327aa3c96dc960 else 0)) else (if j < 378 then (if j = 360 then 0x803ff71b47529bbba0f87ad368f4b29139c else 0) else (if j < 388 then (if j = 378 then 0x803ff5e2774e24db75a57fd439208b8c3b0 else 0) else (if j = 388 then 0x800015e1d97b98ad01f54c26b880a9bcaa7 else 0)))) else (if j < 472 then (if j < 470 then (if j = 440 then 0x800016e4f5a0a01ae2156a2209ba2eda434 else 0) else (if j < 471 then (if j = 470 then 0x8000161e378194ab461d4ee738a8e0af68a else 0) else (if j = 471 then 0x800016125a91533ad5f04fa7e8f0e7ad26e else 0))) else (if j < 473 then (if j = 472 then 0x80001655fc87541cc1de496718bcbfbae8e else 0) else (if j < 474 then (if j = 473 then 0x8000153dfa7e19ac5a0c4ee6d880b1b96a0 else 0) else (if j = 474 then 0x800015fe389393abe1c54be7b8fcc9b6a73 else 0))))) else (if j < 534 then (if j < 531 then (if j < 477 then (if j = 475 then 0x8000152e3388167bda024da7b8b4beb7287 else 0) else (if j = 477 then 0x803c8ffd128114c805a5f197b679ab45e59 else 0)) else (if j < 532 then (if j = 531 then 0x803ff0fe18f0eb3891138b9a3dd3f40c0a0 else 0) else (if j < 533 then (if j = 532 then 0x803ff2616bf32e474d7b8b9aadb3f80b09b else 0) else (if j = 533 then 0x803f3105aff1ec1899658c9a9d9fff084a5 else 0)))) else (if j < 539 then (if j < 535 then (if j = 534 then 0x803ff255bcf069b7f15b8819ee2ff60a4a0 else 0) else (if j < 536 then (if j = 535 then 0x803ff379a5f228e6f16e8319fe2fa9190c1 else 0) else (if j = 536 then 0x803ff14558f92e67dd978d59cd4ff2080cd else 0))) else (if j < 540 then (if j = 539 then 0x803947012effe2b5319b619b2eb18e7c5a4 else 0) else (if j < 544 then (if j = 540 then 0x8039f64d7fffe215058a6219feed9b751b6 else 0) else (if j = 544 then 0x803e42f91aee2f984d658d1b6d07ff05cc1 else 0)))))) else (if j < 744 then (if j < 551 then (if j < 548 then (if j < 547 then (if j = 546 then 0x803ff3e94ef0ed07c934859aedebdd0b8bb else 0) else (if j = 547 then 0x803ff4c914f02bf601ba845a6e07c8138b3 else 0)) else (if j < 549 then (if j = 548 then 0x803ff6786cefec84ea31831b0dc7c1168b4 else 0) else (if j < 550 then (if j = 549 then 0x803ff3b8e8f62e167dcf875b1d9fc414cb4 else 0) else (if j = 550 then 0x803ff35919f52b173dbd869a7dffdd0e4ac else 0)))) else (if j < 569 then (if j < 553 then (if j = 551 then 0x803ff58521f06746b19f7e5a2e63a9168ce else 0) else (if j < 558 then (if j = 553 then 0x803ff75860efa7b5b2237e5abe17a4180d1 else 0) else (if j = 558 then 0x8038c531b5ffe3558d6564da6e917f73ddd else 0))) else (if j < 574 then (if j = 569 then 0x803d8a69d35c9bf606db4d6a5878d9ffd2b else 0) else (if j < 632 then (if j = 574 then 0x803d5a423652a0445ad14ca8c864ceffd54 else 0) else (if j = 632 then 0x8000159654b881f90704822bd9dccec04f5 else 0))))) else (if j < 766 then (if j < 759 then (if j < 757 then (if j = 744 then 0x8000191ceb81a0c39fcf62d85a5a3bc0d2c else 0) else (if j < 758 then (if j = 757 then 0x8000188960979fd4e6e56a99aa363bb3932 else 0) else (if j = 758 then 0x800018f8ee88df1447a86458ea6a37c111c else 0))) else (if j < 764 then (if j = 759 then 0x800018855c86df452f2468997a023fba92b else 0) else (if j < 765 then (if j = 764 then 0x800019a2526460a8259f6ea428e75556522 else 0) else (if j = 765 then 0x80001a773520e4a7d56a72e4789f9c49107 else 0)))) else (if j < 779 then (if j < 767 then (if j = 766 then 0x800014f2177ca21dcd294e60197a1edfcc7 else 0) else (if j < 777 then (if j = 767 then 0x80001575fd84e3dcc925509ff97a29d38e7 else 0) else (if j = 777 then 0x8000169aee845f38e9306864f8d36252d2f else 0))) else (if j < 781 then (if j = 779 then 0x800015122485a0ede8fc4c20599619de0d2 else 0) else (if j < 782 then (if j = 781 then 0x800015f9f38b230c6d1950a0498e2dd20e1 else 0) else (if j = 782 then 0x80001639dc95e43ba912522039aa36c7cf6 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 280 oHint uHint (280+k)) 496 7 := by
  decide +kernel


theorem checked : Rows 280 281 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row280

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
