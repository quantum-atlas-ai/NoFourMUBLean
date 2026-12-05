import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row370

private def oHint (j : Nat) : Nat := (if j < 572 then (if j < 550 then (if j < 543 then (if j < 534 then (if j < 532 then (if j = 531 then 0x803cd2b0faf4fff4fd4135563e9bbe76c76 else 0) else (if j < 533 then (if j = 532 then 0x7e3cb36891fd7ff419903018ae73cd7645d else 0) else (if j = 533 then 0x7c3d42f498fb7ff4c5833896eeafc871065 else 0))) else (if j < 535 then (if j = 534 then 0x767c838092f5fff51d67341a7e63a07e842 else 0) else (if j < 536 then (if j = 535 then 0x703ac4886eef3ff4f970345bfe7f6b81c4a else 0) else (if j = 536 then 0x80fcf2d526fffa74ad4d27d81f27c66c090 else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x787bf44c40fffcd449c2301c4df7ca7504a else 0) else (if j < 545 then (if j = 544 then 0x7fbc23a49afffc4439a22d992e57e467c8b else 0) else (if j = 545 then 0x78bad51806fffcb385fb329c3dcfbc74458 else 0))) else (if j < 548 then (if j < 547 then (if j = 546 then 0x76bcf40c7afffec4856f259bbec3c77205a else 0) else (if j = 547 then 0x6ebb954405f7bff42db6311dee478b82c1d else 0)) else (if j < 549 then (if j = 548 then 0x6cf3678801d87664be1b4ba07c5f118487b else 0) else (if j = 549 then 0x73fb451401fbbfa3c5d5329b2e8f9a75c56 else 0))))) else (if j < 565 then (if j < 553 then (if j < 551 then (if j = 550 then 0x6f7b04ec01f67f04bdbf389c4e5b847b43b else 0) else (if j < 552 then (if j = 551 then 0x66f8c62001eb3c8545aa36607def4585434 else 0) else (if j = 552 then 0x6b75e6c801e437a50df540616cc33e83c56 else 0))) else (if j < 563 then (if j < 562 then (if j = 553 then 0x67b0f84801cd72e5ba1350a25c0eda86c8d else 0) else (if j = 562 then 0xaed0dffe4445480a0d9eadcaf4bdcddd612 else 0)) else (if j < 564 then (if j = 563 then 0xabd08ffdf9424a3a31cdb00c6465a8e4e11 else 0) else (if j = 564 then 0xaed0cffe2337cc49edbbaa0a84f1bce4a11 else 0)))) else (if j < 568 then (if j < 566 then (if j = 565 then 0xaa908ffe1c474bc969aca98c14b9b2e0e20 else 0) else (if j < 567 then (if j = 566 then 0xab113ffdef400bd99de9a1cdc4a5ade6a19 else 0) else (if j = 567 then 0xab524ffe4c5307597190a34c8509e3d5e1a else 0))) else (if j < 570 then (if j < 569 then (if j = 568 then 0xa9516ffe0e4e4b48f9c29f0e34b9badea2a else 0) else (if j = 569 then 0xaad21ffe124d87f9b1c9a48e1499c5dce1a else 0)) else (if j < 571 then (if j = 570 then 0xb0101ffe213f8d2999a6b44a0475a0e422d else 0) else (if j = 571 then 0xaa90bffdf54d8a3981cfab4e4425a1e1a2a else 0)))))) else (if j < 696 then (if j < 689 then (if j < 633 then (if j < 573 then (if j = 572 then 0xb311affe2a44c8fa19abb24a4469c0e0a22 else 0) else (if j < 574 then (if j = 573 then 0xac90effe3a53c9a9398cae8c146dbbda231 else 0) else (if j = 574 then 0xb0513ffe4048cb991999a5cb34cdc8dfa28 else 0))) else (if j < 635 then (if j < 634 then (if j = 633 then 0x21d5060da5a706d70ffff759dbe45a2f280 else 0) else (if j = 634 then 0x2493a679f691c706a7fff499cb905f39675 else 0)) else (if j < 688 then (if j = 635 then 0x2d9116060f880956cffbffd8babc463baa0 else 0) else (if j = 688 then 0x3f50a7122e7849c73bb8ffd6a9d07f49a89 else 0)))) else (if j < 692 then (if j < 690 then (if j = 689 then 0x2f92c6f1de9704f773d2ffd7dad87b39a76 else 0) else (if j < 691 then (if j = 690 then 0x3411d619b4a64567c3daffd64af87737694 else 0) else (if j = 691 then 0x299135f5dda3447717fff9976ba86134a91 else 0))) else (if j < 694 then (if j < 693 then (if j = 692 then 0x3b10d6e9b9ad41c817abffd5ca9ca336689 else 0) else (if j = 693 then 0x4090e70df68d87c7b79effd6a9d49741e8d else 0)) else (if j < 695 then (if j = 694 then 0x4a0f9709fe82caa78b9fffd4f97c944a2a1 else 0) else (if j = 695 then 0x4fd00721c19947683b85ffd37978bd47a99 else 0))))) else (if j < 703 then (if j < 699 then (if j < 697 then (if j = 696 then 0x39cf161ddd9c06d75bdcffd58aa86e3caaa else 0) else (if j < 698 then (if j = 697 then 0x311016c1e89c447753cfffd83ab47334697 else 0) else (if j = 698 then 0x42cf373a3e7749a7639bffd739788b44e9e else 0))) else (if j < 701 then (if j < 700 then (if j = 699 then 0x424e76b5a6a188b76bb8ffd59a04833bebf else 0) else (if j = 700 then 0x50cf5821be8cc8e7cf7cffd46928c047a9c else 0)) else (if j < 702 then (if j = 701 then 0x51ce583d9e840d47239fffd40914984b2c1 else 0) else (if j = 702 then 0x4a0db7118fa9c6278fb6ffd31a109d3eabc else 0)))) else (if j < 706 then (if j < 704 then (if j = 703 then 0x524ed7913db0c7a80f95ffd2998cbc40abc else 0) else (if j < 705 then (if j = 704 then 0x5a8ed88d5b9b8907cb89ffd1a90cd24a6b0 else 0) else (if j = 705 then 0x514dd8c91faf86f7779dffd32974bf3e2c2 else 0))) else (if j < 747 then (if j < 745 then (if j = 706 then 0x608e5b28bd958c36dba2ffd0f894d64d2ca else 0) else (if j = 745 then 0x5fcdf9e892b4c96777a6ffd018fcd945ed7 else 0)) else (if j < 769 then (if j = 747 then 0x6dd0ccd001a74fd6bf7bec90e83512556d1 else 0) else (if j = 769 then 0x924d7edc824f13e80f48ffcc94a91476b23 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 508 then (if j < 461 then (if j < 458 then (if j < 440 then (if j = 420 then 0x803ff82d5a78b8e122e051a6d6037383949 else 0) else (if j = 440 then 0x803ff554f98b2ff892666766b7471771147 else 0)) else (if j < 459 then (if j = 458 then 0x803ff8611472776642046027bb2d2f835f9 else 0) else (if j < 460 then (if j = 459 then 0x803ff6a180877145e62d68660b6d3f7f1e8 else 0) else (if j = 460 then 0x803ff56564822fd6769f69674b7d43765ec else 0)))) else (if j < 463 then (if j < 462 then (if j = 461 then 0x803ff75d2788f185d65267e8ab1d387b5ea else 0) else (if j = 462 then 0x803ff671507a74965a4a5de5abe945825e6 else 0)) else (if j < 464 then (if j = 463 then 0x803ff63d5892ee46226160a6bbd5587ddcf else 0) else (if j < 465 then (if j = 464 then 0x803ff67545703536567365e72b65307c1fc else 0) else (if j = 465 then 0x803ff619157d72e6a6965ee7abc94a7ade4 else 0))))) else (if j < 674 then (if j < 584 then (if j < 509 then (if j = 508 then 0x803ff715327db007124e5f276b81507bded else 0) else (if j = 509 then 0x803ff6f8ef68349786865d687b7142795fe else 0)) else (if j < 589 then (if j = 584 then 0x803a1419dcfa0b1ffc7e884c8f461f4bdff else 0) else (if j < 658 then (if j = 589 then 0x803c15e98bfb0cdb55667a4e1ffe1d4a1f7 else 0) else (if j = 658 then 0x803ff4d9a7d62d67f8f98408ce8e7c50e0a else 0)))) else (if j < 685 then (if j < 682 then (if j = 674 then 0x800019f57295a655260cbe528876255e626 else 0) else (if j = 682 then 0x80001a9d079f273595ffc0534882265a21d else 0)) else (if j < 687 then (if j = 685 then 0x80001d00839ce774ca26c85298621f56a26 else 0) else (if j < 719 then (if j = 687 then 0x80001b58d0a366454a18c213588e1e5961d else 0) else (if j = 719 then 0x80059ffc708a26237632c9574825fb5e1ef else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 370 oHint uHint (370+k)) 400 13 := by
  decide +kernel


theorem checked : Rows 370 371 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row370

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
