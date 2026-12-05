import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row368

private def oHint (j : Nat) : Nat := (if j < 570 then (if j < 549 then (if j < 543 then (if j < 534 then (if j < 532 then (if j = 531 then 0x7b3e047cb7edbff3f56e1fd9cef7a58844b else 0) else (if j < 533 then (if j = 532 then 0x79fe75444ff7bff2d1c2145d4edbbf8a021 else 0) else (if j = 533 then 0x76fe94c84bf4fff3cdb0215a4f27b582836 else 0))) else (if j < 535 then (if j = 534 then 0x737e85544df1fff3c19c175ecedb9690c0d else 0) else (if j < 536 then (if j = 535 then 0x6cfcc66028ecbff391a216e13ee7599640d else 0) else (if j = 536 then 0x79bf1448e7fd3aa3f564121a6fffc27b04f else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x75bdd61001fa7c6301fb10e10e5fc589010 else 0) else (if j < 545 then (if j = 544 then 0x79bec52839fffdc329ca101c8f1bec7a442 else 0) else (if j = 545 then 0x767996fc01ee7972de291f612d8f8987c4b else 0))) else (if j < 547 then (if j = 546 then 0x71bf95cc25ffff531da203e0bf5fc38840f else 0) else (if j < 548 then (if j = 547 then 0x6ebb372801eb7cb30dee18636e176295c0e else 0) else (if j = 548 then 0x6df408c801d2b483ca3b34e49c6b0392866 else 0))))) else (if j < 563 then (if j < 552 then (if j < 550 then (if j = 549 then 0x71b9472801e8fb63360322e04e1b5989851 else 0) else (if j < 551 then (if j = 550 then 0x6e39370401e43aa419f22920cdf3468cc42 else 0) else (if j = 551 then 0x67b817d801df78c455e122652dab1796431 else 0))) else (if j < 553 then (if j = 552 then 0x6c76282801dbf5141a222965ccb72693447 else 0) else (if j < 562 then (if j = 553 then 0x6831396801c7b0b502313ee5bc0ec593081 else 0) else (if j = 562 then 0xb551cffe4e3e861b0d8eaa4d44d1eddb9dd else 0)))) else (if j < 566 then (if j < 564 then (if j = 563 then 0xb451dffe033c48fb39abaf4d2495d1e0de3 else 0) else (if j < 565 then (if j = 564 then 0xb7523ffe2a318b1b0d96a7cb8529eae09dd else 0) else (if j = 565 then 0xb3123ffe2a430aaa6d80a7cce4f5dddcdef else 0))) else (if j < 568 then (if j < 567 then (if j = 566 then 0xb4138ffdfe3dcb1a89b2a04e04f9dfe0dea else 0) else (if j = 567 then 0xb0d34ffe5b4e855a497c9f0f2515fed49e6 else 0)) else (if j < 569 then (if j = 568 then 0xb193cffe224d4a69d5889d4eb509e8da1f9 else 0) else (if j = 569 then 0xb213affe244a466a8da5a2cf34c9e9d9deb else 0)))))) else (if j < 693 then (if j < 634 then (if j < 573 then (if j < 571 then (if j = 570 then 0xba11affe293a4bfacd78b3c9e4b9d3e01fd else 0) else (if j < 572 then (if j = 571 then 0xb392affe0a4a08fa719eab0e446dcbdd5ff else 0) else (if j = 572 then 0xbb930ffe3440071b318bb0caf499ecde1ef else 0))) else (if j < 574 then (if j = 573 then 0xb4524ffe4c5007ea3165ad0d1499dfd7e01 else 0) else (if j < 633 then (if j = 574 then 0xb812dffe504509fa1572a40c0509f4db9f5 else 0) else (if j = 633 then 0x251466c9ad9889666ffff89acb241941e96 else 0)))) else (if j < 689 then (if j < 635 then (if j = 634 then 0x26532769e58849b5e3fff55b4ae81d49e86 else 0) else (if j < 688 then (if j = 635 then 0x2ed0f705f6804bf60ff8ffd9ca400c48ab6 else 0) else (if j = 688 then 0x4010c7fe0d73cc866fb6ffd749845251ea0 else 0))) else (if j < 691 then (if j < 690 then (if j = 689 then 0x3152a7adcf8e07e6c3d2ffd88a604546e8c else 0) else (if j = 690 then 0x3611a691b49d07e737dbffd69a8c4243ab0 else 0)) else (if j < 692 then (if j = 691 then 0x2b1106bdd39947565bfff798db2425442a4 else 0) else (if j = 692 then 0x3bd0c769aba5c44783b2ffd5da507140ea6 else 0))))) else (if j < 699 then (if j < 696 then (if j < 694 then (if j = 693 then 0x4150f7d9d8874a770ba0ffd709886a4aea6 else 0) else (if j < 695 then (if j = 694 then 0x4b4fc7f1e37c4d56cb9effd5592c6b522b9 else 0) else (if j = 695 then 0x51d027b1b292c9f7ab84ffd3592c984f2b7 else 0))) else (if j < 697 then (if j = 696 then 0x3acee6e1d09349569be1ffd64a443647ec4 else 0) else (if j < 698 then (if j = 697 then 0x30d007b1c197473687d5ffd8da683b3f2b0 else 0) else (if j = 698 then 0x430f58420c740c56979fffd7d9305d4d2b4 else 0)))) else (if j < 702 then (if j < 700 then (if j = 699 then 0x440e77999197cb46c3bbffd6099c5146ed9 else 0) else (if j < 701 then (if j = 700 then 0x52cfa90d9c854bf71f7dffd478d49c4fab5 else 0) else (if j = 701 then 0x548eb965797c5026679affd458b47553ad8 else 0))) else (if j < 705 then (if j < 703 then (if j = 702 then 0x4c0db7c9859fc8c6e3baffd379a46f496d8 else 0) else (if j = 703 then 0x558f181531a84a47a394ffd229289a4a2dc else 0)) else (if j < 745 then (if j = 705 then 0x548e39b506a40a16db9dffd319049a48adc else 0) else (if j = 745 then 0x644ebab47ea9cc96f7a1ffcf9888c04eef3 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 508 then (if j < 460 then (if j < 440 then (if j < 421 then (if j = 420 then 0x803d68ed4b83712007553dedb58f2b9c52a else 0) else (if j = 421 then 0x803ff7fd88771f632bdf3e305563289e906 else 0)) else (if j < 458 then (if j = 440 then 0x803ff560ac9cad3862a358ae1656e788119 else 0) else (if j < 459 then (if j = 458 then 0x803ff934f77237c615f948f3f98ceaa41b6 else 0) else (if j = 459 then 0x803ff78d6887b1758e23503249ccf9a05a8 else 0)))) else (if j < 463 then (if j < 461 then (if j = 460 then 0x803ff64d4782303622974fb369e4ff98dae else 0) else (if j < 462 then (if j = 461 then 0x803ff83d0b8931d5924750747978f39d1ac else 0) else (if j = 462 then 0x803ff7513479b5260a4342b2aa4501a4d9f else 0))) else (if j < 464 then (if j = 463 then 0x803ff71d3e92ee85c25d46733a3514a098c else 0) else (if j < 465 then (if j = 464 then 0x803ff759266f75d616684d3359ccec9d5bc else 0) else (if j = 465 then 0x803ff6f4f57d33865a9043f41a2d069dda1 else 0))))) else (if j < 527 then (if j < 521 then (if j < 509 then (if j = 508 then 0x803ff7f5167df066ca4544b439d50a9f5a7 else 0) else (if j < 520 then (if j = 509 then 0x803ff7d4cb67b557567c42f4e9d0ff9c5b9 else 0) else (if j = 520 then 0x800014da8c6a263bd5406d5d066a7dabdaf else 0))) else (if j < 522 then (if j = 521 then 0x8000153e316b299bd1476b1ca64a86b11a5 else 0) else (if j < 523 then (if j = 522 then 0x800016c62a6be74b31376b9cb67e80ad9ac else 0) else (if j = 523 then 0x800016022b61a83b3d7d691db66e80ad1ab else 0)))) else (if j < 640 then (if j < 529 then (if j = 527 then 0x800016edc86aa96b1577691d066281b11a6 else 0) else (if j < 639 then (if j = 529 then 0x80001711d86ba98ab96d671d86828cac9a5 else 0) else (if j = 639 then 0x80001615ad81e109725b3aae2989bea517e else 0))) else (if j < 710 then (if j = 640 then 0x800016e9868e590a067a37ae398db3a7189 else 0) else (if j < 719 then (if j = 710 then 0x80001525ba9fd9669f3f2df10a05cca0d6a else 0) else (if j = 719 then 0x8004bffc6989a6537237ce56f80de35fdf5 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 368 oHint uHint (368+k)) 400 15 := by
  decide +kernel


theorem checked : Rows 368 369 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row368

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
