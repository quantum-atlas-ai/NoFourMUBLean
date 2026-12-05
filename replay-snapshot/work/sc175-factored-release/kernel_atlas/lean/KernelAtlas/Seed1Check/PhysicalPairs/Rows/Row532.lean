import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row532

private def oHint (j : Nat) : Nat := (if j < 568 then (if j < 565 then (if j < 563 then (if j = 562 then 0x4ea7c7dfff540e16563d2da616263474353 else 0) else (if j < 564 then (if j = 563 then 0x4ce887d3ff470e268e6629a7c5de277635f else 0) else (if j = 564 then 0x4ae8d7dfff410ee6866f2927b60e2a70f67 else 0))) else (if j < 566 then (if j = 565 then 0x4ca8f85fff4ace16264e272865fe2976f51 else 0) else (if j < 567 then (if j = 566 then 0x4768982fff3f8bb6869324aa15c62c7275f else 0) else (if j = 567 then 0x4f271883ff5c0ba6062d2ce6664a4475333 else 0)))) else (if j < 571 then (if j < 569 then (if j = 568 then 0x4a6878cbff4f0ae60e5926e9b5d62d76f43 else 0) else (if j < 570 then (if j = 569 then 0x4d27684fff524aa66e592c67d5ee3375b45 else 0) else (if j = 570 then 0x4ce987bfff46900672562ba885be0a77b6b else 0))) else (if j < 573 then (if j < 572 then (if j = 571 then 0x4c688823ff4f4c7662562a69359e1a7a352 else 0) else (if j = 572 then 0x4da7f783ff504da6a657312725be1a75763 else 0)) else (if j < 574 then (if j = 573 then 0x4fe81837ff5b0e35f6212e2745f2247ab42 else 0) else (if j = 574 then 0x4b68181fff53cde5f2492b27d6062a74353 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 725 then (if j < 646 then (if j < 580 then (if j < 577 then (if j = 576 then 0x803ff42aa9801cdd2138a3a23525ec53aca else 0) else (if j < 579 then (if j = 577 then 0x803ff4ca8772d78d35b59ea3a5adfc4b6b6 else 0) else (if j = 579 then 0x803ff3fe9875580e158daaa0b5420d4faaf else 0))) else (if j < 631 then (if j < 581 then (if j = 580 then 0x803ff4a67d6a525e35fba621f5ca1c46e9d else 0) else (if j = 581 then 0x803ff4ca8c87931ee9379fe19542094face else 0)) else (if j < 632 then (if j = 631 then 0x803ff954847734f8e5c56978d850c891dad else 0) else (if j = 632 then 0x803ff66ca8986a68929272b98824da805ba else 0)))) else (if j < 720 then (if j < 658 then (if j < 647 then (if j = 646 then 0x803ff4723e8f1a6d25799b250541fa502b8 else 0) else (if j = 647 then 0x803ff36a987f174e817b9d641561ee4eec7 else 0)) else (if j < 710 then (if j = 658 then 0x803ff2fa2585d78f91a5abe1155e0b476c0 else 0) else (if j = 710 then 0x803ff7c62c7bc9766bc132b0a87a4f62e33 else 0))) else (if j < 722 then (if j < 721 then (if j = 720 then 0x800016bd0682e5e97a8548d9a922439a251 else 0) else (if j = 721 then 0x800019296255a858b25248d9a9626394635 else 0)) else (if j < 724 then (if j = 722 then 0x8000185d6855a6c9327846d929526096645 else 0) else (if j = 724 then 0x8000152d099ae549b2804d19c906289b25b else 0))))) else (if j < 732 then (if j < 728 then (if j < 726 then (if j = 725 then 0x8000163d5b7d27096a594c5959364d97643 else 0) else (if j < 727 then (if j = 726 then 0x80001485278ee63a6a804918b90e3d9e658 else 0) else (if j = 727 then 0x800018b9a94429990246499879727193e35 else 0))) else (if j < 730 then (if j < 729 then (if j = 728 then 0x80001799726a25c94a554b59594a539723b else 0) else (if j = 729 then 0x80001661696b65ba1a754818693a539b64a else 0)) else (if j < 731 then (if j = 730 then 0x80001c2e0c0a6d0792164bd899ae818d226 else 0) else (if j = 731 then 0x8004abbe03006b88a63552584976748e228 else 0)))) else (if j < 737 then (if j < 734 then (if j < 733 then (if j = 732 then 0x8000157d7482a489aa734cd9391e3f98652 else 0) else (if j = 733 then 0x8000176db252e669766b499889566295e43 else 0)) else (if j < 736 then (if j = 734 then 0x8000159dac6de699da594cd8693a5597e44 else 0) else (if j = 736 then 0x80001a06082469f86a334d98098e789022d else 0))) else (if j < 739 then (if j < 738 then (if j = 737 then 0x800014b19089e3ca42514f19391a349b64a else 0) else (if j = 738 then 0x800014cdbe6ba56a9e664c57a92a4f9c24b else 0)) else (if j < 740 then (if j = 739 then 0x8000173dbe5c2799862c4e18495e6196632 else 0) else (if j = 740 then 0x8000174a094828195e31511789626a93a33 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 532 oHint uHint (532+k)) 240 11 := by
  decide +kernel


theorem checked : Rows 532 533 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row532

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
