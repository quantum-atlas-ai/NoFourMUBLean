import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row609

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 745 then (if j < 676 then (if j < 671 then (if j < 656 then (if j = 637 then 0x80001921f79d5be699f17d1dd83a1b94db2 else 0) else (if j < 670 then (if j = 656 then 0x8003152a3791401d02f5662087f168bd20e else 0) else (if j = 670 then 0x800015dd53a2a6e77e5e4e1249e2439f66c else 0))) else (if j < 674 then (if j < 672 then (if j = 671 then 0x8000149d6691aeb802414b92ba0a2e9f27d else 0) else (if j = 672 then 0x803ffbb1f035ab2692015996cb2661a9d64 else 0)) else (if j < 675 then (if j = 674 then 0x803ffce5f151a97479e757971a8e7cb0159 else 0) else (if j = 675 then 0x803ffd1d944ceda609a355578ac24cb416e else 0)))) else (if j < 708 then (if j < 702 then (if j < 699 then (if j = 676 then 0x803ffbe9c845e6c6961f5818caa662ab162 else 0) else (if j = 699 then 0x8037e7e92c7e1a0687a05b5ff501aa6a7ff else 0)) else (if j < 705 then (if j = 702 then 0x8037d7fd3b899785f7ab5a1fe4d5bc6a3ff else 0) else (if j = 705 then 0x8037ca0c9789d815ffbd57e0f501ab69fff else 0))) else (if j < 742 then (if j < 741 then (if j = 708 then 0x80001879daa590a76698751e478e11991ee else 0) else (if j = 741 then 0x80001a60e35ea7f80688aa5102c6d68d68e else 0)) else (if j < 743 then (if j = 742 then 0x80001ab4ab43e758fee1acd0126eea892a4 else 0) else (if j = 743 then 0x80001ac8fe5fa638764fac5132dec68da8c else 0))))) else (if j < 754 then (if j < 749 then (if j < 746 then (if j = 745 then 0x8037cbe0088f98e55fdc576194e9b267fff else 0) else (if j < 747 then (if j = 746 then 0x80344d080184db052bad5ce1a555c56abaf else 0) else (if j = 747 then 0x8035fd840179db651fb85b216535a76efce else 0))) else (if j < 751 then (if j < 750 then (if j = 749 then 0x80335fa8015e1dc4ab955ee1558dbf70f8c else 0) else (if j = 750 then 0x802fcffc7e346135574a64a1361dc975736 else 0)) else (if j < 752 then (if j = 751 then 0x80383ffcd21561c45ba758a3c54d7f6d3de else 0) else (if j = 752 then 0x800019c50b5166998a72a891e2d6cc8929d else 0)))) else (if j < 758 then (if j < 756 then (if j < 755 then (if j = 754 then 0x800018d17859e39a2a2aa353a372a88769a else 0) else (if j = 755 then 0x800019f11a47a26aaa7aa81272e6b686ab2 else 0)) else (if j < 757 then (if j = 756 then 0x8000192d6c42634a826ba552934eb883ea8 else 0) else (if j = 757 then 0x800019c15f6422d9122fa5131372a88ae8f else 0))) else (if j < 761 then (if j < 759 then (if j = 758 then 0x80001a64fd56a3a88ab0a81142fac98ae9d else 0) else (if j = 759 then 0x80001a01544fe2795a6fa613139aa484e9b else 0)) else (if j < 762 then (if j = 761 then 0x8000197d925ea3f9f5d7a653a3969f89687 else 0) else (if j = 762 then 0x800018e5a34e204b9204a156340272802a7 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 609 oHint uHint (609+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 609 oHint uHint (609+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 609 oHint uHint (609+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 609 oHint uHint (609+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 609 oHint uHint (609+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 609 oHint uHint (609+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 609 oHint uHint (609+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 609 oHint uHint (609+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 609 oHint uHint (609+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 609 oHint uHint (609+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 609 oHint uHint (609+k)) 160 14 := by
  decide +kernel


theorem checked : Rows 609 610 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row609

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
