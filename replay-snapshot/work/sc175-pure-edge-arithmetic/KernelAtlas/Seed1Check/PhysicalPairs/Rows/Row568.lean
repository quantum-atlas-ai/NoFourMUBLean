import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row568

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 721 then (if j < 713 then (if j < 682 then (if j < 658 then (if j = 576 then 0x803ffa8db2769656baba692be635efcbcf2 else 0) else (if j = 658 then 0x803ff8592472d70a86e3776825f616be914 else 0)) else (if j < 684 then (if j = 682 then 0x800014e3806fe457c9555cf78831f07cd26 else 0) else (if j < 685 then (if j = 684 then 0x80001a172e2e6a56b94b58f73861fd7d51e else 0) else (if j = 685 then 0x8000157f5267e40801735a75f849fb7fd2b else 0)))) else (if j < 716 then (if j < 714 then (if j = 713 then 0x80001893075ee85619585637889a007c117 else 0) else (if j < 715 then (if j = 714 then 0x80001d666d2cedd5bd4b57b5886a057d930 else 0) else (if j = 715 then 0x800015d6e57ea327a595587448820680d31 else 0))) else (if j < 718 then (if j = 716 then 0x800016eef56d2567b55e5635285e0681533 else 0) else (if j < 720 then (if j = 718 then 0x8000186647792647119b5632a87e178293d else 0) else (if j = 720 then 0x80001b354b90a7e615a758f12826218394f else 0))))) else (if j < 727 then (if j < 723 then (if j < 722 then (if j = 721 then 0x80001d294d7d2ac53d80563348161b8413e else 0) else (if j = 722 then 0x80001c31697c67a5c1b65931483a1f8294b else 0)) else (if j < 724 then (if j = 723 then 0x800018a1fd8a2856dd80527108862b8294e else 0) else (if j < 725 then (if j = 724 then 0x800019d1699d27b6659b5730182e2885957 else 0) else (if j = 725 then 0x800019e98099aa46616450b157fa378994c else 0)))) else (if j < 731 then (if j < 728 then (if j = 727 then 0x80001b298c826ad6416850f1b8023688947 else 0) else (if j < 730 then (if j = 728 then 0x80001af9728da8d63982537198162386d53 else 0) else (if j = 730 then 0x80001e2d9761ac849d7253b3483e2084139 else 0))) else (if j < 736 then (if j = 731 then 0x80001c31bc5bab86957351710816328854f else 0) else (if j < 739 then (if j = 736 then 0x80001ad9cb7ae976117d50f0e832318814f else 0) else (if j = 739 then 0x800018edc193aab75d3349f0a7da438e15c else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 568 oHint uHint (568+k)) 208 7 := by
  decide +kernel


theorem checked : Rows 568 569 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row568

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
