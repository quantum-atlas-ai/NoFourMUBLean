import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row576

private def oHint (j : Nat) : Nat := (if j < 750 then (if j = 634 then 0x7875760cc4f7ed25a5a68b69a5fd880cfff else 0) else (if j = 750 then 0xa628b8a42effd529fdd26327c9e44ad69dd else 0))

private def uHint (j : Nat) : Nat := (if j < 715 then (if j < 677 then (if j < 613 then (if j < 603 then (if j < 602 then (if j = 601 then 0x800017d22c8e186991c568e87995afa4532 else 0) else (if j = 602 then 0x80001732949450494e0160ea69b5c5a2920 else 0)) else (if j < 605 then (if j = 603 then 0x800017121f8f1769860f6468e991b7a6d2d else 0) else (if j < 606 then (if j = 605 then 0x800016e64196d9f8bde166e9099db1a153b else 0) else (if j = 606 then 0x800017a62d9e567915cb6568a9ddaea3d30 else 0)))) else (if j < 672 then (if j < 614 then (if j = 613 then 0x80001636969d8fd92a1c5c28a959c7851d9 else 0) else (if j = 614 then 0x800016ea94938ec94e1f59e8a935cc85de4 else 0)) else (if j < 673 then (if j = 672 then 0x80001053e3769c9ab5a44f2a09437e51115 else 0) else (if j < 675 then (if j = 673 then 0x8000117fca73dfea496a50e958ff8256511 else 0) else (if j = 675 then 0x8000104f6e9c9f8a81654d69b92792590f6 else 0))))) else (if j < 682 then (if j < 679 then (if j < 678 then (if j = 677 then 0x8000112385885cda619d51a899376b55d27 else 0) else (if j = 678 then 0x800012fb5477615a0172552838c3735e511 else 0)) else (if j < 680 then (if j = 679 then 0x8000119336919f5a5d87522868ff775d50b else 0) else (if j < 681 then (if j = 680 then 0x80001376c3951e6999b6572748ef525d932 else 0) else (if j = 681 then 0x800011aae9ae1f39d9815128490b775d50f else 0)))) else (if j < 685 then (if j < 683 then (if j = 682 then 0x8000103300b99eda617a4da8d94f885b8fa else 0) else (if j = 683 then 0x8000109f09b79c5a019e4f2869677157d1b else 0)) else (if j < 686 then (if j = 685 then 0x8000120e91b55e99f5a55327891b675fd16 else 0) else (if j < 687 then (if j = 686 then 0x8000124e13d8e0d9698750a7a9137e62d00 else 0) else (if j = 687 then 0x800010ee7ed01eb9ed964f27f9737b5d502 else 0)))))) else (if j < 754 then (if j < 742 then (if j < 717 then (if j < 716 then (if j = 715 then 0x800014a9beca1e68a9db582649074962133 else 0) else (if j = 716 then 0x800014c1c6c2dff93dac5626a8db5666d1f else 0)) else (if j < 723 then (if j = 717 then 0x8000164d01d9e31849c057e658b76668911 else 0) else (if j < 741 then (if j = 723 then 0x80001b981eb9e6d701ed60a5284f506c122 else 0) else (if j = 741 then 0x800019e24a922594358f9d2889664259d03 else 0)))) else (if j < 744 then (if j < 743 then (if j = 742 then 0x800019c63a79a45555d69ae7c94e68588fe else 0) else (if j = 743 then 0x80001a4a689364b45956a1e8f95e4d53cf7 else 0)) else (if j < 752 then (if j = 744 then 0x80001a7a4b86e4f38dc99f28c94a53598ef else 0) else (if j < 753 then (if j = 752 then 0x800019426382a4a5d9849a28295e5e56909 else 0) else (if j = 753 then 0x8000195e848ca565ed229d68895e5153d0d else 0))))) else (if j < 759 then (if j < 756 then (if j < 755 then (if j = 754 then 0x800018be9486a396655398e8e9665a54d0b else 0) else (if j = 755 then 0x800019526978a216a59899e7e9567054508 else 0)) else (if j < 757 then (if j = 756 then 0x800019128e70e30691989828d95680520f9 else 0) else (if j < 758 then (if j = 757 then 0x8000199e8c92a335194b9da969724b540fe else 0) else (if j = 758 then 0x800019ea50876284b9c19ba899625158cfe else 0)))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x800019de858022553d919de8b9565354107 else 0) else (if j = 760 then 0x800018fa907264374d55992819527951d0a else 0)) else (if j < 766 then (if j = 761 then 0x8000196ebc8ca44614f09ee9a95e584f501 else 0) else (if j < 777 then (if j = 766 then 0x803ff8aa4b08c76efb387d26042486d66c0 else 0) else (if j = 777 then 0x8000181e9778232605d4875dd847b43bd57 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 576 oHint uHint (576+k)) 192 15 := by
  decide +kernel


theorem checked : Rows 576 577 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row576

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
