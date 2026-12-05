import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row620

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 668 then (if j < 643 then (if j < 638 then (if j < 635 then (if j < 634 then (if j = 633 then 0x803ffb299e4eeb166e1559224d1db789d4c else 0) else (if j = 634 then 0x803ffbd5c7482ad5023b5a214d49dc8553a else 0)) else (if j < 636 then (if j = 635 then 0x803ffd515f462af5822b58e39d29aa8bd39 else 0) else (if j < 637 then (if j = 636 then 0x8000159174946ad83e1b4b9ada59db89e8e else 0) else (if j = 637 then 0x8000161547a2a5e8ce1b491a1a81e98ca7d else 0)))) else (if j < 640 then (if j < 639 then (if j = 638 then 0x80001641b4886aa89dca519c1a19de8627c else 0) else (if j = 639 then 0x8000153d83862e58d9fa4b1b5a55d789a91 else 0)) else (if j < 641 then (if j = 640 then 0x8000165d5a966519c9f74a9a9a65ee8ca6f else 0) else (if j < 642 then (if j = 641 then 0x800014b90c9f29996a5842993ac1e191a8d else 0) else (if j = 642 then 0x800015cd2b9b65f8c26847d9da69e78ee87 else 0))))) else (if j < 662 then (if j < 659 then (if j < 644 then (if j = 643 then 0x80001590dfaa6399ae7441989ac5f193a7e else 0) else (if j = 644 then 0x8000166d06a76038fe8647595a75f590a77 else 0)) else (if j < 660 then (if j = 659 then 0x8000187de6829b382e346e64e9918a855f3 else 0) else (if j < 661 then (if j = 660 then 0x800018862577612769f173a569c591851c3 else 0) else (if j = 661 then 0x80001825f385e076de31712439d1ab851c3 else 0)))) else (if j < 665 then (if j < 663 then (if j = 662 then 0x80001981d48fd8e7921b72e4f9999c7bdf1 else 0) else (if j < 664 then (if j = 663 then 0x80001855e388d617fe876be4a931958560d else 0) else (if j = 664 then 0x80001939f4841d77460674a509b599805d3 else 0))) else (if j < 666 then (if j = 665 then 0x8000198e0d95dde6e5a276e58a1da9755c3 else 0) else (if j < 667 then (if j = 666 then 0x800018fe208e1737721a72a609819a7b5ea else 0) else (if j = 667 then 0x8000195a3d8a1e6671c478e5a9c5ab7adb6 else 0)))))) else (if j < 697 then (if j < 691 then (if j < 688 then (if j < 669 then (if j = 668 then 0x8000183e358c2026f5cd736539f1ac7e9bb else 0) else (if j = 669 then 0x80001835f3951bc65a5b6fe429a1c0801d5 else 0)) else (if j < 689 then (if j = 688 then 0x803ffee9135eeb23fe0e51631d01c78ad4a else 0) else (if j < 690 then (if j = 689 then 0x803ffcb14b5c6ad5960d51a25d25d28495c else 0) else (if j = 690 then 0x803ffc59496328461a0f52a42cadb88bd56 else 0)))) else (if j < 694 then (if j < 692 then (if j = 691 then 0x803ffc01b2542705124d58e30ce9d887137 else 0) else (if j < 693 then (if j = 692 then 0x803ffd78f066e5a5f2454ca4eccdcf8196b else 0) else (if j = 693 then 0x803fff58955cea655a2b4d247d15b587161 else 0))) else (if j < 695 then (if j = 694 then 0x803c0ffcac6928d4361a53644c25b98e566 else 0) else (if j < 696 then (if j = 695 then 0x803d3ffc747367c49e204b252c25c08d179 else 0) else (if j = 696 then 0x803ffe65305da6d46a3f53a4ccb5bf8cd3b else 0))))) else (if j < 707 then (if j < 699 then (if j < 698 then (if j = 697 then 0x803ffd4d4542a7c6066554a3ad15cc8414b else 0) else (if j = 698 then 0x803c5ffca14f68c5025c55646cadb884564 else 0)) else (if j < 702 then (if j = 699 then 0x803baffc8e57a6356e5a56a5bc39a58ad62 else 0) else (if j < 703 then (if j = 702 then 0x803a7ffcc169e3541a6055655bbdc58b969 else 0) else (if j = 703 then 0x80377ffc576a2465aa535565bb51b28c191 else 0)))) else (if j < 764 then (if j < 708 then (if j = 707 then 0x800014c559a26898465349597a9ddb8de8c else 0) else (if j < 709 then (if j = 708 then 0x800015950bb15e296e9545d7bab1f695273 else 0) else (if j = 709 then 0x80001408f3abe61926b341d7dae1e295a8c else 0))) else (if j < 765 then (if j = 764 then 0x800abe8e540062f70a14929ee6a5e37f640 else 0) else (if j < 766 then (if j = 765 then 0x800dce765a006566a206901eb719e77ea31 else 0) else (if j = 766 then 0x8000197d4e3f630a9e7f979a65762e7a68e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 620 oHint uHint (620+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 620 oHint uHint (620+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 620 oHint uHint (620+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 620 oHint uHint (620+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 620 oHint uHint (620+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 620 oHint uHint (620+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 620 oHint uHint (620+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 620 oHint uHint (620+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 620 oHint uHint (620+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 620 oHint uHint (620+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 620 oHint uHint (620+k)) 160 3 := by
  decide +kernel


theorem checked : Rows 620 621 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row620

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
