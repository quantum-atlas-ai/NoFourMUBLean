import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row364

private def oHint (j : Nat) : Nat := (if j < 572 then (if j < 551 then (if j < 543 then (if j < 534 then (if j < 532 then (if j = 531 then 0x743ea340b6ff7ff4655b2b982f0beb72842 else 0) else (if j < 533 then (if j = 532 then 0x737cc4486bfffdc3adb12a1b6e83de7343d else 0) else (if j = 533 then 0x707d83c862fffe346da333592ecfde6d045 else 0))) else (if j < 535 then (if j = 534 then 0x6c7df42858ffff04618a285d0ed3cd79410 else 0) else (if j < 536 then (if j = 535 then 0x65fcb5282cfb7ff4218e259edf1f9c7e007 else 0) else (if j = 536 then 0x757c93790afff874a96023999efbd969c89 else 0)))) else (if j < 546 then (if j < 544 then (if j = 543 then 0x6f3b75242afff9e3f1e52adeddf3d671c36 else 0) else (if j < 545 then (if j = 544 then 0x73bb847472fffa1429bc2b9b3e33ea66878 else 0) else (if j = 545 then 0x6f39560401faf9337e14319f0d97b27344b else 0))) else (if j < 549 then (if j < 547 then (if j = 546 then 0x6c7c04f45cfffba43197219e6ea3ce6fc47 else 0) else (if j = 547 then 0x677ad61801f87c83add929a0fe47997ec0b else 0)) else (if j < 550 then (if j = 549 then 0x6af9661c01f5bb73bdf0321e3e338d74c4f else 0) else (if j = 550 then 0x67f965ec01f27ad485e135df0e1b8078039 else 0))))) else (if j < 565 then (if j < 562 then (if j < 552 then (if j = 551 then 0x6177e6d401ec3904c9cf2f630def5481028 else 0) else (if j < 553 then (if j = 552 then 0x6635a75001e6b4f49a103863bce3527fc43 else 0) else (if j = 553 then 0x63b0e8b001d0b0d55a2548e42c3aef83c7b else 0))) else (if j < 563 then (if j = 562 then 0xb693fffe3c44094a6184af0c251dcad7dfc else 0) else (if j < 564 then (if j = 563 then 0xb3d38ffdf3408b7a7db2b0cdb4c9a4df1fc else 0) else (if j = 564 then 0xb6940ffe1837cd8a3d9dab4bb549bdde5fd else 0)))) else (if j < 568 then (if j < 566 then (if j = 565 then 0xb2538ffe14464d09b992aa8d7515aedb60a else 0) else (if j < 567 then (if j = 566 then 0xb2d48ffde840cd49ddc6a34ec511ade0603 else 0) else (if j = 567 then 0xb2550ffe43520889b57ba44df555ddd1a03 else 0))) else (if j < 570 then (if j < 569 then (if j = 568 then 0xb0d49ffe074e8ca941a1a08f551db7d9212 else 0) else (if j = 569 then 0xb2551ffe0e4d0939f1aaa60f1501c1d7a04 else 0)) else (if j < 571 then (if j = 570 then 0xb8938ffe1a3ece5a0184b5cae4e1a1dd618 else 0) else (if j = 571 then 0xb2d3effdf54c4b89cdacad0f14a19edba14 else 0)))))) else (if j < 695 then (if j < 688 then (if j < 633 then (if j < 573 then (if j = 572 then 0xbb152ffe27444a1a7586b48ad4e1c0da60b else 0) else (if j < 574 then (if j = 573 then 0xb493fffe37524ac9916db04d14d5b6d4e1a else 0) else (if j = 574 then 0xb7d4bffe39494cb97176a7cbc531cbd9614 else 0))) else (if j < 634 then (if j = 633 then 0x2751c5f5b5a3076723f6ffdb3be8332d279 else 0) else (if j < 635 then (if j = 634 then 0x28103665fe8f0736b3fffe5b4bb8303566e else 0) else (if j = 635 then 0x368f36021286cb26ebd9ffda9ad4373a692 else 0)))) else (if j < 691 then (if j < 689 then (if j = 688 then 0x478f570a2d788b874f97ffd859fc7146e7e else 0) else (if j < 690 then (if j = 689 then 0x38d0f6e9e49507078faeffd97ae07039269 else 0) else (if j = 690 then 0x3d104601b8a58767dfb7ffd7eb086b35e89 else 0))) else (if j < 693 then (if j < 692 then (if j = 691 then 0x2e0e55d1dba4450727f8ffd8ebe43d2fa8b else 0) else (if j = 692 then 0x42cf66ddb1aec398278effd72ac89833282 else 0)) else (if j < 694 then (if j = 693 then 0x488fa705f18e8987c77fffd84a048a3ee83 else 0) else (if j = 694 then 0x528eb70df983cc879b7effd699ac8747297 else 0))))) else (if j < 702 then (if j < 698 then (if j < 696 then (if j = 695 then 0x588f5715b99b49385363ffd4d9a0b144692 else 0) else (if j < 697 then (if j = 696 then 0x424da60dd89d08a76fbfffd73ad05f39aa0 else 0) else (if j = 697 then 0x388e46c9da9ec62757b4ffd9bae46630e8f else 0))) else (if j < 700 then (if j < 699 then (if j = 698 then 0x4ace074235780b676f7fffd8d9b07c41694 else 0) else (if j = 699 then 0x4b4d56b999a2ca877f9cffd73a307538ab6 else 0)) else (if j < 701 then (if j = 700 then 0x598ec845ae8e4ad7db5dffd5d954b444693 else 0) else (if j = 701 then 0x5b8de8798984cf57277fffd599388b48ab7 else 0)))) else (if j < 705 then (if j < 703 then (if j = 702 then 0x534ce71980abc8079b99ffd4aa34913bab5 else 0) else (if j < 704 then (if j = 703 then 0x5bce67992bb309982776ffd3e9acb33deb7 else 0) else (if j = 704 then 0x644ea8b9479d8b17d367ffd31928c747aa9 else 0))) else (if j < 745 then (if j < 706 then (if j = 705 then 0x5b0d590901b108f77b82ffd47990b53b6bb else 0) else (if j = 706 then 0x6b0e9bb493960e96cf85ffd248accc4b2c3 else 0)) else (if j < 747 then (if j = 745 then 0x6a8e3a3c6fb64ba77b89ffd14908d1442d2 else 0) else (if j = 747 then 0x7812ccfc01a35326d346e352f83522582bb else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 508 then (if j < 461 then (if j < 458 then (if j < 440 then (if j = 420 then 0x803ff859457bb4d0a73e4deb36476784509 else 0) else (if j = 440 then 0x803ff554c3962e18a68a62e9c7870d7590d else 0)) else (if j < 459 then (if j = 458 then 0x803ff879087637a61606606d9b3502881ae else 0) else (if j < 460 then (if j = 459 then 0x803ff6b5768b7165b231682bfb75148419e else 0) else (if j = 460 then 0x803ff5815985efe64ea068ecdb7d1c7b9a6 else 0)))) else (if j < 463 then (if j < 462 then (if j = 461 then 0x803ff7751d8c7195b25367ee4b210e805a2 else 0) else (if j = 462 then 0x803ff68d457e74c6224e5d2bbbe11b8799b else 0)) else (if j < 464 then (if j = 463 then 0x803ff6554e966e55ee665fac7bcd3283587 else 0) else (if j < 465 then (if j = 464 then 0x803ff6913973f566327365ecdb6506811b5 else 0) else (if j = 465 then 0x803ff6390a8132f67e985e2d4bb9238059e else 0))))) else (if j < 674 then (if j < 584 then (if j < 509 then (if j = 508 then 0x803ff7292681f036e2515ead6b8125819a1 else 0) else (if j = 509 then 0x803ff714e06c34d766875cee1b6d197edb6 else 0)) else (if j < 589 then (if j = 584 then 0x803b33edcfffcc3fc87d89ceaf560d4ade9 else 0) else (if j < 658 then (if j = 589 then 0x803d05d179ffcd5add817950fff20c4b9db else 0) else (if j = 658 then 0x803ff4cd96daec080509844a9e6e6c50e02 else 0)))) else (if j < 687 then (if j < 682 then (if j = 674 then 0x80001a3d639be5f521f6c89698c5f4595ec else 0) else (if j < 685 then (if j = 682 then 0x80001b14eba4a7258de9cc1768d5f2549e0 else 0) else (if j = 685 then 0x80001da461a0e754b215d596e8c9e6505e3 else 0))) else (if j < 710 then (if j = 687 then 0x80001c00b1a7a6452a05cf1798e5e9535dc else 0) else (if j < 719 then (if j = 710 then 0x800014e5cc9d5bd70b043bacaaa6098a970 else 0) else (if j = 719 then 0x80081ffc8686a5b3b620ce5a8875d55b5c4 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 364 oHint uHint (364+k)) 416 3 := by
  decide +kernel


theorem checked : Rows 364 365 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row364

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
