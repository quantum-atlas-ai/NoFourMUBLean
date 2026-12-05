import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row339

private def oHint (j : Nat) : Nat := (if j < 560 then (if j < 538 then (if j < 525 then (if j < 522 then (if j < 521 then (if j = 520 then 0x60edf79434a27449ad9499e70a29e5aa801 else 0) else (if j = 521 then 0x5eec181001a872798db49766ea29f8a2c1c else 0)) else (if j < 523 then (if j = 522 then 0x66ecc968019b6f097dcf9d6819a1caa6434 else 0) else (if j < 524 then (if j = 523 then 0x642db90c0198314955d5a227d9b5d0aa409 else 0) else (if j = 524 then 0x676db93401946f69e1d7aa289959afa8020 else 0)))) else (if j < 529 then (if j < 526 then (if j = 525 then 0x6aec4a680190acd919f7a2a7e95db6a6c48 else 0) else (if j < 528 then (if j = 526 then 0x6d2cfaec0187aa694e12ac68a8f19ba684c else 0) else (if j = 528 then 0x6aec2aa0018b6ba91611a5e7e929b8a504d else 0))) else (if j < 530 then (if j = 529 then 0x696c69cc01902c69b9fdaa284909b3a2c49 else 0) else (if j < 537 then (if j = 530 then 0x692b89e8018f2c398a09a8e7a911b9a1456 else 0) else (if j = 537 then 0xce273a81f23c4bd6ffff6cbb6384c0bedee else 0))))) else (if j < 554 then (if j < 540 then (if j < 539 then (if j = 538 then 0xd924cb85e82a4cf6fbff7537532896d79eb else 0) else (if j = 539 then 0xd9663bc597410ba6efff7af802a09dd45ef else 0)) else (if j < 541 then (if j = 540 then 0xd9e71b99dd370bd69bff6c3992c4add1a04 else 0) else (if j < 542 then (if j = 541 then 0xdd652c2983354b8793ff82b5029c85e39dd else 0) else (if j = 542 then 0xe4a5ec29cb2a0d76b3ff78b5129877ea1f7 else 0)))) else (if j < 557 then (if j < 555 then (if j = 554 then 0xce28d982202f8f0747ff673bc3f4b1c1de5 else 0) else (if j < 556 then (if j = 555 then 0xceea69aa09374e772bff627c43a8c2c21f1 else 0) else (if j = 556 then 0xdde5fb31eb214eb75fff787503647be55d6 else 0))) else (if j < 558 then (if j = 557 then 0xdb679b6de7280c775bff6b7812eca1db5fa else 0) else (if j < 559 then (if j = 558 then 0xdfe90b79d12ecd86ffff6c7772b896e19fe else 0) else (if j = 559 then 0xe3282bb1c5220dd7a7ff743472c87def9ec else 0)))))) else (if j < 673 then (if j < 603 then (if j < 600 then (if j < 561 then (if j = 560 then 0xd1ea596a1b265057b3ff6739a404a1d01d8 else 0) else (if j = 561 then 0xd328fa4dc13a0d47bbff73b91364a4d01d4 else 0)) else (if j < 601 then (if j = 600 then 0x6debaad8018a69399a0fab2818d19fa2070 else 0) else (if j < 602 then (if j = 601 then 0x6deb4b1c0186e8096e2aaa27d8c1a9a087a else 0) else (if j = 602 then 0x6d6bbbdc0182a818f628aaa7d8f1a3a3868 else 0)))) else (if j < 606 then (if j < 604 then (if j = 603 then 0x6caa8b40018628394a2ba7e748ddb39f081 else 0) else (if j < 605 then (if j = 604 then 0x6feb0c8c018063793642aba798a99da088d else 0) else (if j = 605 then 0x6c6c1af00181a8c9b22ab3e858a197a0464 else 0))) else (if j < 607 then (if j = 606 then 0x6eaafb780183e5c9c62faf27d8859b9e08e else 0) else (if j < 672 then (if j = 607 then 0x6e2b8c1c01792519a244b3a7d885949f47e else 0) else (if j = 672 then 0x89b23696ab5b4918a376ffd6c880af57e72 else 0))))) else (if j < 679 then (if j < 675 then (if j < 674 then (if j = 673 then 0x8bf1f72ed542cce8a350ffd52814ba5da82 else 0) else (if j = 674 then 0x89725612b25e4958f76bffd4d86cb95a681 else 0)) else (if j < 676 then (if j = 675 then 0x8c31666eac56cb68b768ffd55820b85de7f else 0) else (if j < 677 then (if j = 676 then 0x877285969c7047391b6cffd5688cb955e84 else 0) else (if j = 677 then 0x85f3261ea46488f91b59ffd4387cc355293 else 0)))) else (if j < 683 then (if j < 680 then (if j = 679 then 0x8972266aa959cb68ef52ffd4a828c159a8f else 0) else (if j < 682 then (if j = 680 then 0x84b336ee506c8a58e754ffd2a850d4532ac else 0) else (if j = 682 then 0x8b31b53a9e6c49e94b5dffd3b80cc55da93 else 0))) else (if j < 685 then (if j = 683 then 0x873294fa8c7907f98f59ffd28844ce58ea2 else 0) else (if j < 687 then (if j = 685 then 0x873275826379c9a94f53ffd2d830d057aa6 else 0) else (if j = 687 then 0x8bf1d4228b8088d9e34fffd1c7c4d4606ab else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 668 then (if j < 646 then (if j < 475 then (if j < 470 then (if j < 466 then (if j = 421 then 0x803ff7ae2664575e2166c4de06123d3766e else 0) else (if j = 466 then 0x803ff875386df2c43eb86eefeac522655dc else 0)) else (if j < 471 then (if j = 470 then 0x803ff7a94f68ad95f2d26c2f6aed3c5f9e5 else 0) else (if j = 471 then 0x803ff7858574ec152ebd75ef1aa52c5fde3 else 0))) else (if j < 592 then (if j < 587 then (if j = 475 then 0x803ff6e96b6f6be5a2fa7ab02a6921585fa else 0) else (if j = 587 then 0x802fc4fe3bbce2bd9c017dd50c5255565f5 else 0)) else (if j < 593 then (if j = 592 then 0x803ff589cde36917b4c77d0d4fc2933e1c3 else 0) else (if j < 638 then (if j = 593 then 0x8033a5de26beeb6acc0177535cda6e55df3 else 0) else (if j = 638 then 0x803b46abfd5aab45d4cd4afffa8dbf48154 else 0))))) else (if j < 660 then (if j < 654 then (if j < 651 then (if j = 646 then 0x8039372950eca0962da27a56effe04419a6 else 0) else (if j = 651 then 0x803947555fe7d8b67e037416affe1c42da5 else 0)) else (if j < 656 then (if j = 654 then 0x803986958aea17b7fdae79954ffe1e431a1 else 0) else (if j < 657 then (if j = 656 then 0x8038c6497ef00a19ce1a75153ffe384119f else 0) else (if j = 657 then 0x803966816df1c90a95f377150ffe353f1a4 else 0)))) else (if j < 664 then (if j < 662 then (if j = 660 then 0x800014a1d57ca238eeb65baa8b15ef72d6b else 0) else (if j = 662 then 0x800015d587921b08d2db5aea5b0ddf73d80 else 0)) else (if j < 665 then (if j = 664 then 0x80001599a0871e98bacb5b6a6af5e57417b else 0) else (if j < 666 then (if j = 665 then 0x800015e1c3951dd88a755da9ab05ef7217a else 0) else (if j = 666 then 0x80001539de935978a2cc596a4b29f271577 else 0)))))) else (if j < 704 then (if j < 699 then (if j < 694 then (if j < 688 then (if j = 668 then 0x80001401f291e0c88a9d592acb4dfc7155e else 0) else (if j = 688 then 0x80001a5d2b9a67554211b495b85a2f5d217 else 0)) else (if j < 695 then (if j = 694 then 0x80001c1489ad2764b61ebc95c8562a5920b else 0) else (if j < 696 then (if j = 695 then 0x80001c606ab0e6751611be57387a18579f9 else 0) else (if j = 696 then 0x800019cd2e9b66357234af95c85a2b5f627 else 0)))) else (if j < 701 then (if j < 700 then (if j = 699 then 0x80001b9488a5e6855a40b555f82e2a5ae28 else 0) else (if j = 700 then 0x8001ed8401b66644ce30bf96f84e1957603 else 0)) else (if j < 702 then (if j = 701 then 0x80058dc801b2e6946e3fb896c81e255c20e else 0) else (if j < 703 then (if j = 702 then 0x80001c8879ae25145e47bad5e84a1c5ae17 else 0) else (if j = 703 then 0x80013d8801aee5f51a3ebc57885a1557a07 else 0))))) else (if j < 736 then (if j < 706 then (if j < 705 then (if j = 704 then 0x80073e6001b125543e3fbb5888520c5bdf3 else 0) else (if j = 705 then 0x80046dd401aee484d653b897982a135ba12 else 0)) else (if j < 734 then (if j = 706 then 0x800dde8001a8e4249254aed9b82a0d62e01 else 0) else (if j < 735 then (if j = 734 then 0x800015832e782477557859eca99e3d6b97c else 0) else (if j = 735 then 0x800015cf5a7522874d6657adf9c6326a178 else 0)))) else (if j < 740 then (if j < 739 then (if j = 736 then 0x8000170fb1486646f14c562eb9e6366796d else 0) else (if j = 739 then 0x800016773b6fe5577538572c999a3e6c985 else 0)) else (if j < 745 then (if j = 740 then 0x800016b3ad5525b6d547566ff9be3366569 else 0) else (if j < 746 then (if j = 745 then 0x800beec001a12424ca56b0da083206619fd else 0) else (if j = 746 then 0x800eaffc048fa4c46e56b09b7835fa635ea else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 339 oHint uHint (339+k)) 432 12 := by
  decide +kernel


theorem checked : Rows 339 340 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment pass336 (append_segment pass352 pass368)) (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)))))

end Row339

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
