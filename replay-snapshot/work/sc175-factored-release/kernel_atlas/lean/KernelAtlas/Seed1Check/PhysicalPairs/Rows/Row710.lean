import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row710

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 728 then (if j < 720 then (if j < 716 then (if j < 714 then (if j = 713 then 0x80023b8afc006467b5f075a1b884bb75f4e else 0) else (if j < 715 then (if j = 714 then 0x800cfcda980066d77dea7d210918fe752d8 else 0) else (if j = 715 then 0x8000191312199f58c21c7321c78ce480b44 else 0))) else (if j < 717 then (if j = 716 then 0x80001ac2e709623842117661b7f4d880729 else 0) else (if j < 718 then (if j = 717 then 0x8000199adf26a3782ddf6fa0e848fd7eb1f else 0) else (if j = 718 then 0x80001a8afe0163289a026f216880bb78765 else 0)))) else (if j < 723 then (if j < 721 then (if j = 720 then 0x803ffb33b70ca3d63d81834d9c2d583fbb7 else 0) else (if j < 722 then (if j = 721 then 0x803c4b57d60066867950818f5c513c433a4 else 0) else (if j = 722 then 0x803a5adbac006507018f818fbc09504af80 else 0))) else (if j < 725 then (if j = 723 then 0x800019b6e21d653875ce6a20e8c4ee7bf2f else 0) else (if j < 727 then (if j = 725 then 0x803ffd17a3056495057d8b4dac313539bd0 else 0) else (if j = 727 then 0x80370c936f0065561d9488124bc13849b6b else 0))))) else (if j < 734 then (if j < 731 then (if j < 729 then (if j = 728 then 0x803ecc2bb60064a6216f898dec394a3d7ac else 0) else (if j < 730 then (if j = 729 then 0x803b7c6b6a00624675be8c4fdbd55341b82 else 0) else (if j = 730 then 0x80338bc383006776997283936ba5395234d else 0))) else (if j < 732 then (if j = 731 then 0x802f8c5f22006546f1b988164b214c5630c else 0) else (if j < 733 then (if j = 732 then 0x803ffbdf950fa27599ad8b8cabd15f423ad else 0) else (if j = 733 then 0x8039abdb790064267db388502bbd534b36d else 0)))) else (if j < 737 then (if j < 735 then (if j = 734 then 0x803e1db36300634519bb920e7bf1333b3b5 else 0) else (if j < 736 then (if j = 735 then 0x803ffce38e052365619d920cdbe9513d3a9 else 0) else (if j = 736 then 0x8035cc9b52006626299f8a52bb89454df4b else 0))) else (if j < 739 then (if j < 738 then (if j = 737 then 0x803ffd3b5216604529be960d7b895e377b5 else 0) else (if j = 738 then 0x803d0ddf270060e5adef97cf5bb14238f9c else 0)) else (if j < 740 then (if j = 739 then 0x803bbe0f4a0064b54d9994506be92d3979a else 0) else (if j = 740 then 0x803b6e5f2a006484edc197908bb12a3cb8e else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 710 oHint uHint (710+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 710 oHint uHint (710+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 710 oHint uHint (710+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 710 oHint uHint (710+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 710 oHint uHint (710+k)) 64 9 := by
  decide +kernel


theorem checked : Rows 710 711 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row710

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
