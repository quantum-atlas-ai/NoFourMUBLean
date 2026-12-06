import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row309

private def oHint (j : Nat) : Nat := (if j < 589 then (if j < 518 then (if j < 514 then (if j < 511 then (if j = 509 then 0x82b255d4849b581ffe147ccdfd8a6e84d4f else 0) else (if j < 513 then (if j = 511 then 0xb8aadb1d8c794d4ffcf1b455b72c8ede9fe else 0) else (if j = 513 then 0xbd6b4b3183740f3ffcecba15772896e4dcc else 0))) else (if j < 516 then (if j < 515 then (if j = 514 then 0xc12c4b61717050bffceac254f704bee09a5 else 0) else (if j = 515 then 0xc0ed2b7964714eaffd0cc954572096dc9c3 else 0)) else (if j < 517 then (if j = 516 then 0xc16e0bd95a6fcdcffd12c11497442cf21e9 else 0) else (if j = 517 then 0xbeeceb816274cf6ffcf2c6d5c6cc69e15e6 else 0)))) else (if j < 585 then (if j < 519 then (if j = 518 then 0xbeedcbd55e768d8ffcf9c294a6f44fe3e0d else 0) else (if j < 584 then (if j = 519 then 0xc1ad7b51576ed09ffd10d014770cd2d3d94 else 0) else (if j = 584 then 0xa7276999b3870e8ffcdf9e983774e8c9618 else 0))) else (if j < 587 then (if j < 586 then (if j = 585 then 0xb2696a41a47b915ffcc5a697275c9ee1df7 else 0) else (if j = 586 then 0xb3699aa9967fcd3ffceaac97273088df609 else 0)) else (if j < 588 then (if j = 587 then 0xa72759e1a18c885ffd2c9e590744ddcb61c else 0) else (if j = 588 then 0xb3eb4b3577810b0ffd04ac1617643ee8a32 else 0))))) else (if j < 596 then (if j < 592 then (if j < 590 then (if j = 589 then 0xb86a0ad5967753bffc9bae96e6fca8e59dc else 0) else (if j < 591 then (if j = 590 then 0xb9aacafd827991effcb8b697b6ac7fe69e5 else 0) else (if j = 591 then 0xbaac5b81687ace4ffce6b9d646e840e9213 else 0))) else (if j < 594 then (if j < 593 then (if j = 592 then 0xbc6b0b418e74146ffc89af97969c65f31f0 else 0) else (if j = 593 then 0xb2aaab1586844eaffcb6aa96871862e1a3d else 0)) else (if j < 595 then (if j = 594 then 0xbfec8b61746e512ffce6b696d6f848f99cb else 0) else (if j = 595 then 0xbf6bbb4d7572933ffcb9bcd7669081ee1b8 else 0)))) else (if j < 644 then (if j < 598 then (if j < 597 then (if j = 596 then 0xbcabcb317974d12ffcd4bdd686b49fdf1d8 else 0) else (if j = 597 then 0xc1ee7ba9556d114ffcf6c0d676cc44f39ce else 0)) else (if j < 643 then (if j = 598 then 0xc56e7ba54e6791affd10c915c6fc85ef57d else 0) else (if j = 643 then 0x45d142fcdcb41468efff301bbe51e871e57 else 0))) else (if j < 708 then (if j < 707 then (if j = 644 then 0x4750f36ce2afd3c8c7ff2b1b8e19dc73281 else 0) else (if j = 707 then 0x471001ed04bc557893ff35d8be91a47469a else 0)) else (if j < 709 then (if j = 708 then 0x4acee27502b15538c7ff2c1ade85ed7824a else 0) else (if j = 709 then 0x49ce61b8eab85748fbff331a4e61bc7b664 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 535 then (if j < 469 then (if j < 386 then (if j < 363 then (if j < 360 then (if j = 345 then 0x8000163e9c9fd56aa9455a69997c9bdb193 else 0) else (if j = 360 then 0x803ff77b2d5adabbbce07d95f7f08ba4f82 else 0)) else (if j < 366 then (if j = 363 then 0x803ff58f0e60605c70dd8157181057a6b88 else 0) else (if j < 378 then (if j = 366 then 0x803ff76efb4a1e0c3d037b96b7f09396baf else 0) else (if j = 378 then 0x803ff6325f56a3fb9d8a8615b8b45e9cb85 else 0)))) else (if j < 388 then (if j < 387 then (if j = 386 then 0x8000159a1c77d73c86074668e7d88fc1ecb else 0) else (if j = 387 then 0x800016463a88943bd1d846e8f838b1bc6a4 else 0)) else (if j < 440 then (if j = 388 then 0x800015a9d275d86d9dfe44a887b479c82dc else 0) else (if j < 467 then (if j = 440 then 0x800016c0f49d1f7ad63b5e2588ddfde0c79 else 0) else (if j = 467 then 0x80001615ee78971c562347e807d0abbe6c6 else 0))))) else (if j < 474 then (if j < 471 then (if j < 470 then (if j = 469 then 0x8000168a3789526b620047688840cdb7e9d else 0) else (if j = 470 then 0x800015de387ad44bde284668f7e4afbcebc else 0)) else (if j < 472 then (if j = 471 then 0x800015d65c8ad2db65f846a9a83cb6bae9c else 0) else (if j < 473 then (if j = 472 then 0x80001629f78153ed51e54168e7f490c72c1 else 0) else (if j = 473 then 0x800014f9f877998cf216472897b880c5ed3 else 0)))) else (if j < 531 then (if j < 475 then (if j = 474 then 0x800015ce378dd36c69ca436978409ac3ea2 else 0) else (if j < 476 then (if j = 475 then 0x800014e63581165c660c452977ec8ec4eb9 else 0) else (if j = 476 then 0x800015c6208554fbba1a48685818b8bbaad else 0))) else (if j < 532 then (if j = 531 then 0x803fa0f20af2ac889d047c9bed1fff178b3 else 0) else (if j < 533 then (if j = 532 then 0x803f327d55f36f674d757d1c6cebff17cb1 else 0) else (if j = 533 then 0x803e31219cf16d28a15e7edc4cd3ff154be else 0)))))) else (if j < 632 then (if j < 549 then (if j < 546 then (if j < 544 then (if j = 535 then 0x803ff37d8cf52a56e564741bbda7b9234cb else 0) else (if j = 544 then 0x803d432908ed70584d62819c7c7bff100d6 else 0)) else (if j < 547 then (if j = 546 then 0x803ff3f533f36e87cd2976dc9d43ee158ca else 0) else (if j < 548 then (if j = 547 then 0x803ff4e8f3f2ad85e9b6755c2d63db1e0bc else 0) else (if j = 548 then 0x803ff6b040f2ae04c635755ccd27d91f8b9 else 0)))) else (if j < 553 then (if j < 550 then (if j = 549 then 0x803ff3bcc5fa2fa671cc79dc9d13d81ccbd else 0) else (if j = 550 then 0x803ff364f6f8aca735b9785c3d67f017cb5 else 0)) else (if j < 569 then (if j = 553 then 0x803ff7a42ff269158e28709c5d9fbb208d1 else 0) else (if j < 574 then (if j = 569 then 0x803c6a9ddb61db05e2cb422d96f8d6ffd84 else 0) else (if j = 574 then 0x803cfa7638579f543ac442abc728c6ffda2 else 0))))) else (if j < 766 then (if j < 758 then (if j < 744 then (if j = 632 then 0x8000152664b480e97b1372ede954c9d18f4 else 0) else (if j = 744 then 0x800018d4f47c21d3fbc651dd492224d353a else 0)) else (if j < 764 then (if j = 758 then 0x800018a8fa83a014a79d539dd92e1fd352e else 0) else (if j < 765 then (if j = 764 then 0x8000195253696118458f6426277f506a139 else 0) else (if j = 765 then 0x800019e3212ee498115e672657438a5f927 else 0)))) else (if j < 779 then (if j < 767 then (if j = 766 then 0x800015062378e20de9204462b8c21ee84d2 else 0) else (if j < 777 then (if j = 767 then 0x800015920880e3cce51e47a268c628dbcf3 else 0) else (if j = 777 then 0x8000166ae587dfc9092660a627d36562d39 else 0))) else (if j < 781 then (if j = 779 then 0x8000152a308160de08f54262e8e219e6cdb else 0) else (if j < 782 then (if j = 781 then 0x8000160dfe8762fc851347a2a8da2ada0ef else 0) else (if j = 782 then 0x80001655e691a42bbd0e49e268fa31cfd06 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 0 16 := by
  exact threshold_segment 309 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 16 16 := by
  exact threshold_segment 309 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 32 16 := by
  exact threshold_segment 309 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 48 16 := by
  exact threshold_segment 309 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 64 16 := by
  exact threshold_segment 309 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 80 16 := by
  exact threshold_segment 309 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 96 16 := by
  exact threshold_segment 309 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 112 16 := by
  exact threshold_segment 309 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 128 16 := by
  exact threshold_segment 309 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 144 16 := by
  exact threshold_segment 309 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 160 16 := by
  exact threshold_segment 309 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 176 16 := by
  exact threshold_segment 309 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 192 16 := by
  exact threshold_segment 309 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 208 16 := by
  exact threshold_segment 309 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 224 16 := by
  exact threshold_segment 309 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 240 16 := by
  exact threshold_segment 309 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 256 16 := by
  exact threshold_segment 309 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 272 16 := by
  exact threshold_segment 309 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 288 16 := by
  exact threshold_segment 309 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 304 16 := by
  exact threshold_segment 309 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 320 16 := by
  exact threshold_segment 309 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 336 16 := by
  exact threshold_segment 309 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 352 16 := by
  exact threshold_segment 309 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 368 16 := by
  exact threshold_segment 309 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 384 16 := by
  exact threshold_segment 309 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 400 16 := by
  exact threshold_segment 309 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 416 16 := by
  exact threshold_segment 309 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 432 16 := by
  exact threshold_segment 309 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 448 16 := by
  exact threshold_segment 309 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 309 oHint uHint (309+k)) 464 10 := by
  exact threshold_segment 309 oHint uHint 464 10 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 309 310 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row309

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
