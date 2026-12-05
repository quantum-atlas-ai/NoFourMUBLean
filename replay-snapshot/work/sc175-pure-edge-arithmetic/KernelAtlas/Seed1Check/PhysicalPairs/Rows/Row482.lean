import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row482

private def oHint (j : Nat) : Nat := (if j < 697 then (if j < 691 then (if j < 688 then (if j < 635 then (if j = 634 then 0x1fd8d915ca7b16e21bffaf5c1ec5000d283 else 0) else (if j = 635 then 0x1f95f8b1eb799741fbffa5db3fbcdf076ae else 0)) else (if j < 690 then (if j = 688 then 0x3114678a058759921bcc99980ffd0b17a9a else 0) else (if j = 690 then 0x25d5b6560f9394734fe7921bfffd21062ab else 0))) else (if j < 694 then (if j < 692 then (if j = 691 then 0x1f9627f2058114928fffa59caf110e06a9a else 0) else (if j = 692 then 0x34939546259a942427c88a594ffd490b6ba else 0)) else (if j < 696 then (if j = 694 then 0x3c52c65a2d90d9d2e3998d578ffd201eaa8 else 0) else (if j = 696 then 0x2952b6da3588d6727fde979a2ffd080b2b5 else 0)))) else (if j < 702 then (if j < 699 then (if j < 698 then (if j = 697 then 0x2813a6fe008554b33fff9d19dfe50d02ac7 else 0) else (if j = 698 then 0x36d22772087d9932cbd09816bffd0c136c7 else 0)) else (if j < 701 then (if j = 699 then 0x3451463e3988973357c09058dffd0f0ead5 else 0) else (if j = 701 then 0x429106da0e90daf2c78e8bd62ffd1022ac1 else 0))) else (if j < 705 then (if j < 703 then (if j = 702 then 0x3c504552589717537b9c8957effd2c16ac5 else 0) else (if j = 703 then 0x4890f3f246ab5754af6a7b970ffd521ced1 else 0)) else (if j < 745 then (if j = 705 then 0x478fa53a1c9f1794238f8515affd391a2e0 else 0) else (if j = 745 then 0x55cf83e209bb18e4b35478940ffd53282e1 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 557 then (if j < 540 then (if j < 506 then (if j < 504 then (if j = 503 then 0x800018c548626958325b781aa73a6c8b610 else 0) else (if j < 505 then (if j = 504 then 0x800018f98a62a5088a3b7c5c16ca5e8ee06 else 0) else (if j = 505 then 0x800017a960766798225a72db170e7e8ca12 else 0))) else (if j < 533 then (if j = 506 then 0x8000184dac6ae6171a6c7d9bc6ae748a608 else 0) else (if j < 537 then (if j = 533 then 0x800014ca6a5f6159d2605e5fc7ddda92670 else 0) else (if j = 537 then 0x80001a2190765f171e5c76d6f9b9ea87247 else 0)))) else (if j < 545 then (if j < 541 then (if j = 540 then 0x80001939ad8223166237795549c9ec86e53 else 0) else (if j < 543 then (if j = 541 then 0x800019053a7aa4777e787b1688fdfd8b247 else 0) else (if j = 543 then 0x800016ae175223d8a69058e02772098ee7e else 0))) else (if j < 548 then (if j = 545 then 0x80001711e05d25e7ba9a5c1fb71e1b8d285 else 0) else (if j < 552 then (if j = 548 then 0x8000183dde5be3b6eaae5bdff6e6228c28f else 0) else (if j = 552 then 0x8000181dff4fa1e7c6ac57a047361a8da87 else 0))))) else (if j < 636 then (if j < 592 then (if j < 575 then (if j = 557 then 0x800017e9e76d62277a6e70174901fe89e6b else 0) else (if j < 576 then (if j = 575 then 0x8000187e447bd4778281ac1be8856869660 else 0) else (if j = 576 then 0x80001816588254185e3da95b38bd6e65a6e else 0))) else (if j < 593 then (if j = 592 then 0x80357501b69e810ffe7d6163767270a7993 else 0) else (if j < 632 then (if j = 593 then 0x803575a9d2a0042ffdfe5e6266ea839e1a5 else 0) else (if j = 632 then 0x803ff7dcb379de2d96199db02506b338db7 else 0)))) else (if j < 645 then (if j < 638 then (if j = 636 then 0x800019497d801bca4ddfa9d149cd5e90a33 else 0) else (if j < 639 then (if j = 638 then 0x80001969c76ba1cb0153a650ba097b8f624 else 0) else (if j = 639 then 0x800018f9a668e3db0178a1d0fa197191e2d else 0))) else (if j < 707 then (if j < 658 then (if j = 645 then 0x80001a258477184a99eeaf51f98d5c8ee2a else 0) else (if j = 658 then 0x800015c9eb790c8d5a9aabdc98315667a7b else 0)) else (if j < 710 then (if j = 707 then 0x800018b95e94d5e9f244acd109994f9323b else 0) else (if j = 710 then 0x8000195d279b0c196ef9b395c8e91f93a2d else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 482 oHint uHint (482+k)) 288 13 := by
  decide +kernel


theorem checked : Rows 482 483 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row482

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
