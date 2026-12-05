import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row664

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 718 then (if j < 685 then (if j < 679 then (if j < 675 then (if j = 672 then 0x803e523e728897aff95a7e93b5f910ffe3e else 0) else (if j < 676 then (if j = 675 then 0x803e92260ba7598fd139825405e100ffe3e else 0) else (if j = 676 then 0x803f6265f9a855ffa97981d3e5c51affe2f else 0))) else (if j < 682 then (if j = 679 then 0x803dd40192a698af217b845485ed18ffe12 else 0) else (if j < 683 then (if j = 682 then 0x803fd2bd6ac6588f6166859455b508ffe2e else 0) else (if j = 683 then 0x803f63fd40cbd42ead9f881385b915ffe22 else 0)))) else (if j < 715 then (if j < 686 then (if j = 685 then 0x803f2584bec6d77e61b48854f5c521ffdfc else 0) else (if j < 687 then (if j = 686 then 0x803ff5e436e5593e01a58d54e5a104fee10 else 0) else (if j = 687 then 0x803ff478bfd9d81e59a0895535a119faa19 else 0))) else (if j < 716 then (if j = 715 then 0x803b999801c896bbe2188dd6c60d47ee1d8 else 0) else (if j < 717 then (if j = 716 then 0x803cf8f801c6d8ed01db8ad645ed36f69e2 else 0) else (if j = 717 then 0x80345a5c01b9dd8aae038c99d68d66d01e5 else 0))))) else (if j < 739 then (if j < 729 then (if j < 723 then (if j = 718 then 0x80326c5c019e5d19de2f8cda76c980c9dcc else 0) else (if j < 726 then (if j = 723 then 0x802fad8c018b60c92a228ddbc71584bcdd1 else 0) else (if j = 726 then 0x8039c316148a56ef0dce87175645a0ffd3e else 0))) else (if j < 737 then (if j = 729 then 0x8039d4465770d59f09bd8756965594ffd4f else 0) else (if j < 738 then (if j = 737 then 0x803a33727581d38f519f8896c625aeffd38 else 0) else (if j = 738 then 0x803b1342cb5f55df59b88a96466991ffd44 else 0)))) else (if j < 756 then (if j < 752 then (if j = 739 then 0x803a0516b958d7cef9668916663986ffd5f else 0) else (if j < 754 then (if j = 752 then 0x800015026061e4e932416ae6f4b2599d1eb else 0) else (if j = 754 then 0x800013fa9a62e3f9ee2668a7d45a5fa01e9 else 0))) else (if j < 761 then (if j = 756 then 0x800014469450e30a026a67e8245e5aa3ddb else 0) else (if j < 762 then (if j = 761 then 0x8000150e9c68a499a1d167e7a4ba6099df0 else 0) else (if j = 762 then 0x8000145aa359a21a762764a824965ca1de1 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 664 oHint uHint (664+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 664 oHint uHint (664+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 664 oHint uHint (664+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 664 oHint uHint (664+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 664 oHint uHint (664+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 664 oHint uHint (664+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 664 oHint uHint (664+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 664 oHint uHint (664+k)) 112 7 := by
  decide +kernel


theorem checked : Rows 664 665 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row664

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
