import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row626

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 669 then (if j < 644 then (if j < 638 then (if j < 635 then (if j < 634 then (if j = 633 then 0x803ffb2dd1486b163e08615b2cedd5a1929 else 0) else (if j = 634 then 0x803ffbddf0432ae4e22d62d9fd09fd9cd1a else 0)) else (if j < 636 then (if j = 635 then 0x803ffd4d943f6ae5621c611c5cf5c8a4115 else 0) else (if j < 637 then (if j = 636 then 0x8000154d659a29886e324d948ace0695a70 else 0) else (if j = 637 then 0x800015d138a7a4b8fa344b936aee1998260 else 0)))) else (if j < 641 then (if j < 639 then (if j = 638 then 0x8000160da88ce968e1d853963a820a9125d else 0) else (if j < 640 then (if j = 639 then 0x80001505778b6d090a0c4d555ac5ff95670 else 0) else (if j = 640 then 0x800016214f9b23d9fe094d541aca1e98652 else 0))) else (if j < 642 then (if j = 641 then 0x80001470fda528498a7245927b2e0d9ea6e else 0) else (if j < 643 then (if j = 642 then 0x800015851ba164d8e6804a532ada129b26b else 0) else (if j = 643 then 0x80001540d2afa289ca8d44919b3220a0262 else 0))))) else (if j < 663 then (if j < 660 then (if j < 645 then (if j = 644 then 0x80001620f7ac9f49229c49d27ade239c65e else 0) else (if j < 659 then (if j = 645 then 0x800016718091a628961d5215da5a1093263 else 0) else (if j = 659 then 0x80001879d6845c87ee39769f7a05a68d9cc else 0))) else (if j < 661 then (if j = 660 then 0x8000187e1479e2372df87b1fea2daf8d9a0 else 0) else (if j < 662 then (if j = 661 then 0x80001825e3882166a235791e9a39c98dd9f else 0) else (if j = 662 then 0x80001975c4915a574e207b5f4a09bc841c8 else 0)))) else (if j < 666 then (if j < 664 then (if j = 663 then 0x80001851d28a5797ba8974df29b1b18d1e4 else 0) else (if j < 665 then (if j = 664 then 0x80001931e3865ea7060c7c5f6a1db888dad else 0) else (if j = 665 then 0x80001981fc979f06a1ab7ea01a75cb7d99e else 0))) else (if j < 667 then (if j = 666 then 0x800018f60f8fd8a72e1e7ae099edba831c2 else 0) else (if j < 668 then (if j = 667 then 0x8000194e2c8c5f9631ca7fe0da19c881d95 else 0) else (if j = 668 then 0x8000183a248e2136b5d57aa07a49c785d9a else 0)))))) else (if j < 698 then (if j < 692 then (if j < 689 then (if j < 688 then (if j = 669 then 0x80001839e3969d161e5c785e9a0dde87db0 else 0) else (if j = 688 then 0x803ffecd4a57ab33edff5a9bbccde7a2d25 else 0)) else (if j < 690 then (if j = 689 then 0x803ffca980556af56dff5adafcf5f29c536 else 0) else (if j < 691 then (if j = 690 then 0x803ffc45845ba875f1ff5b9cfc8dd6a392e else 0) else (if j = 691 then 0x803ffbfde14de744f63c615bbcb5fa9ed13 else 0)))) else (if j < 695 then (if j < 693 then (if j = 692 then 0x803ffd5d2c5ea615ce34565d7cb1f099d3e else 0) else (if j < 694 then (if j = 693 then 0x803fff38d6546a953e1b569d0cf1d49f936 else 0) else (if j = 694 then 0x803c9ffce16129241e0b5b1dbc21d2a453e else 0))) else (if j < 696 then (if j = 695 then 0x803e0ffcac6ae844760e52de3c31d9a454a else 0) else (if j < 697 then (if j = 696 then 0x803ffe4d685627145a2c5c9d6c8ddea5113 else 0) else (if j = 697 then 0x803ffd59733c6805d6555c5d9cdde39a128 else 0))))) else (if j < 709 then (if j < 703 then (if j < 699 then (if j = 698 then 0x803cbffcd1486904e64d5d5d9c99d69b13c else 0) else (if j < 702 then (if j = 699 then 0x803c0ffcc14fa675564a5ddf3c35bfa1538 else 0) else (if j = 702 then 0x803b0ffcef62a3d4064f5c5f0bbddfa0d3f else 0))) else (if j < 707 then (if j = 703 then 0x80380ffc836364b592445b602b61c59fd68 else 0) else (if j < 708 then (if j = 707 then 0x8000147548a867586e6f4b92ab16079aa6f else 0) else (if j = 708 then 0x8000153cffb61d5992ac48111b1a22a0a5c else 0)))) else (if j < 765 then (if j < 763 then (if j = 709 then 0x800013b4e4b1e4e942cf4490bb560da3670 else 0) else (if j < 764 then (if j = 763 then 0x80001e464908a506d9fc9797f6a6218264f else 0) else (if j = 764 then 0x800ade4e5e0063570617929ad709fd8423a else 0))) else (if j < 766 then (if j = 765 then 0x800e0e42630065a69a0a901af76dff83a2b else 0) else (if j < 769 then (if j = 766 then 0x800019b9453ba3ca4e8f9ed3d5a25f8566f else 0) else (if j = 769 then 0x80001d622818e0a7962d9558c65a1c82a60 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 626 oHint uHint (626+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 626 oHint uHint (626+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 626 oHint uHint (626+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 626 oHint uHint (626+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 626 oHint uHint (626+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 626 oHint uHint (626+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 626 oHint uHint (626+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 626 oHint uHint (626+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 626 oHint uHint (626+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 626 oHint uHint (626+k)) 144 13 := by
  decide +kernel


theorem checked : Rows 626 627 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row626

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
