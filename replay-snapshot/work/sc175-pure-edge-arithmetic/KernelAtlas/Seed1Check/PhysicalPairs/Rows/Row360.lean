import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row360

private def oHint (j : Nat) : Nat := (if j < 569 then (if j < 549 then (if j < 543 then (if j < 534 then (if j < 532 then (if j = 531 then 0x6cff351867f73ff37d8e1f9baf6fcb80405 else 0) else (if j < 533 then (if j = 532 then 0x6dbcf6382cf57cd2b9e91c5faeb7bd82c01 else 0) else (if j = 533 then 0x697eb59006f9fe7391d6249c8f5bcb79c01 else 0))) else (if j < 535 then (if j = 534 then 0x697c265838ecfb83a5d220e0fe938f87801 else 0) else (if j < 536 then (if j = 535 then 0x643a075820e6fb5379d221233e93518d801 else 0) else (if j = 536 then 0x6cfe6498d0fff8b40d75161affdbd973846 else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x6bfb270c01f177c31e251c233dfbb28140b else 0) else (if j < 545 then (if j = 544 then 0x6c3dc5ec07fffb9339ea175ebefbf173c1e else 0) else (if j = 545 then 0x6cf747d001e635c31e412aa33d37738303c else 0))) else (if j < 547 then (if j = 546 then 0x667c96cc13f8fac331d31122feebb181001 else 0) else (if j < 548 then (if j = 547 then 0x66f8d80806e5b852f61420a52de35d8e001 else 0) else (if j = 548 then 0x67b2f96401d0f1d3a64f37a61c7b0a8dc49 else 0))))) else (if j < 563 then (if j < 552 then (if j < 550 then (if j = 549 then 0x6876c7fc01e1f763721b2e624db74684444 else 0) else (if j < 551 then (if j = 550 then 0x6676e7dc01de76841e1431a29dab3e8583a else 0) else (if j = 551 then 0x6176489001dcb4e4160b2726ad9b208ec1f else 0))) else (if j < 553 then (if j = 552 then 0x667518cc01da31e3d2442b275cc7348cc2d else 0) else (if j < 562 then (if j = 553 then 0x63b089e801c82e34be493e66ec32d78e466 else 0) else (if j = 562 then 0xbd167ffe4242c83b2562b10d7529ecd2dce else 0)))) else (if j < 566 then (if j < 564 then (if j = 563 then 0xbb963ffdfa3f4aeb4586b38df4e1cdd8dd7 else 0) else (if j < 565 then (if j = 564 then 0xbe56dffe19374cfb1d6fad4c3561ecd7dd1 else 0) else (if j = 565 then 0xb9d66ffe1c468c7a7961ad4dc52dd8d51e4 else 0))) else (if j < 567 then (if j = 566 then 0xba57dffdf242ccda918ca60ea539dcd95dc else 0) else (if j < 568 then (if j = 567 then 0xb7d75ffe4e52075a5959a60f4559f9cd9d9 else 0) else (if j = 568 then 0xb7d7dffe16514c19e166a3cf4545e1d2deb else 0)))))) else (if j < 691 then (if j < 633 then (if j < 572 then (if j < 570 then (if j = 569 then 0xb8d7effe1d4dc85a997ca90f551de5d29dd else 0) else (if j < 571 then (if j = 570 then 0xc1568ffe1e3e4dbaf14fb90ac501d1d69f1 else 0) else (if j = 571 then 0xba970ffe064d0ada8574b0cec4c9c6d55f0 else 0))) else (if j < 573 then (if j = 572 then 0xc3181ffe314448eb5957b7cb04fdecd4dde else 0) else (if j < 574 then (if j = 573 then 0xbbd6bffe465289ba513db3cd74edd9cf9f3 else 0) else (if j = 574 then 0xbf17affe444acbba3544ab8bd551f5d31ea else 0)))) else (if j < 688 then (if j < 634 then (if j = 633 then 0x2990a6c5a6984976c3f1ffdcfba8033627c else 0) else (if j < 635 then (if j = 634 then 0x2a0f1771de8709762ff9fddd1b78013e66e else 0) else (if j = 635 then 0x37ce4701f27f4d266fd6ffdc6aac0940298 else 0))) else (if j < 689 then (if j = 688 then 0x48ceb8060a734da6c392ffd9d9e44d49a86 else 0) else (if j < 690 then (if j = 689 then 0x399027bdc88e49071babffdafac4483de6f else 0) else (if j = 690 then 0x3e8f6679ad9e490797b8ffd96ae8413a294 else 0))))) else (if j < 697 then (if j < 694 then (if j < 692 then (if j = 691 then 0x2e8ce6a5c69ac6b6abffffdafbc40636e90 else 0) else (if j < 693 then (if j = 692 then 0x440e97719ca84517df91ffd86ab4733668e else 0) else (if j = 693 then 0x49cf07e9ce884b775b7effd9a9e8674168d else 0))) else (if j < 695 then (if j = 694 then 0x550e37fddc7cce971779ffd8497c6549aa1 else 0) else (if j < 696 then (if j = 695 then 0x5b8ef7ada8954b07ff5dffd6496c93466a1 else 0) else (if j = 696 then 0x444ca6cdc9940a66fbc2ffd92aa0323eaa9 else 0)))) else (if j < 700 then (if j < 698 then (if j = 697 then 0x388d47c9ad990806d7b9ffdb0ae03c34a99 else 0) else (if j < 699 then (if j = 698 then 0x4c4d586603728d66e380ffda4990594469e else 0) else (if j = 699 then 0x4e4cb7a97e984c871b9effd8e9ec4e3dac1 else 0))) else (if j < 703 then (if j < 702 then (if j = 700 then 0x5cce895187860d27635affd729189946ea0 else 0) else (if j = 702 then 0x574c47d973a1c9e7339affd669e06c40ac1 else 0)) else (if j < 705 then (if j = 703 then 0x60ce482d15ab8b87f772ffd4f95499412ca else 0) else (if j = 705 then 0x600d6a24dca58b671b80ffd5a9309c3feca else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 639 then (if j < 462 then (if j < 459 then (if j < 421 then (if j = 420 then 0x803db8cd3c846d7007a542b155e71f9b0d8 else 0) else (if j < 458 then (if j = 421 then 0x803da7d185781ba3c7ff493265fb039a4cb else 0) else (if j = 458 then 0x803ff900e979b7862df84d78ea18d2a4d42 else 0))) else (if j < 460 then (if j = 459 then 0x803ff7595a8ef135a62453f76a5ce4a0d33 else 0) else (if j < 461 then (if j = 460 then 0x803ff62d39892fe6469253381a6cee9953d else 0) else (if j = 461 then 0x803ff811008f7175ba4554f91a08e09d53b else 0)))) else (if j < 465 then (if j < 463 then (if j = 462 then 0x803ff725278134c61a4446b7eac4eaa6528 else 0) else (if j < 464 then (if j = 463 then 0x803ff6f53299ae25de5d49f80ab504a1d19 else 0) else (if j = 464 then 0x803ff7311876f5763a6551383a50d79e14b else 0))) else (if j < 509 then (if j < 508 then (if j = 465 then 0x803ff6d4e883f316828c47f8caa0f59f131 else 0) else (if j = 508 then 0x803ff7c50785b026e24548b93a64f5a0930 else 0)) else (if j < 510 then (if j = 509 then 0x803ff7acbb6f75077a794739aa54ea9d947 else 0) else (if j = 510 then 0x803ff6fcb488ef1766a751f60a010e94d6f else 0))))) else (if j < 685 then (if j < 656 then (if j < 640 then (if j = 639 then 0x800015b9b48362a95a5539f42a05aea5d0d else 0) else (if j < 645 then (if j = 640 then 0x800016a98a9119e9f67537b42a05a2a711a else 0) else (if j = 645 then 0x80001701b38a9ca8ca6e397329d9b4a392a else 0))) else (if j < 657 then (if j = 656 then 0x803ff6c196e4a133125167d67f16326157e else 0) else (if j < 667 then (if j = 657 then 0x803ff6ed76ece2d64d5a61d68f463c5cd94 else 0) else (if j = 667 then 0x803838bf857e5e4599032cfff921d984908 else 0)))) else (if j < 750 then (if j < 710 then (if j = 685 then 0x80001d885ca26714de15d2da8879c755dd1 else 0) else (if j < 719 then (if j = 710 then 0x800014b5bfa45ab61b522873ea65daa411d else 0) else (if j = 719 then 0x8008effc7f8565e3ca22d41a4865c3591d1 else 0))) else (if j < 765 then (if j < 751 then (if j = 750 then 0x800f9ffd064926952a2160ead8fe0f80582 else 0) else (if j = 751 then 0x80034ffdb9306aa445ca42f269922d84d26 else 0)) else (if j < 777 then (if j = 765 then 0x800028bfff242776314234f589a22f87d0e else 0) else (if j = 777 then 0x800016df98612466c13833b439ae3d8691f else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 360 oHint uHint (360+k)) 416 7 := by
  decide +kernel


theorem checked : Rows 360 361 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row360

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
