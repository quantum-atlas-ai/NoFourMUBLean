import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row720

private def oHint (j : Nat) : Nat := (if j = 765 then 0xaa6dbeee34005d4b2576d1594461a0bc186 else 0)

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff56eb48057b9a210e913f5b21740aa2 else 0) else (if j = 742 then 0x803ff57e8d63177ae65ae553b67a0f3ba9e else 0)) else (if j < 752 then (if j = 743 then 0x803ff68af27a95898dc8e45275a22d3f6bf else 0) else (if j < 755 then (if j = 752 then 0x803ff46ed06c587b8dfde5d3b5fe0c3f6b0 else 0) else (if j = 755 then 0x803ff4f6f05d93bbf22ae0534636223a6bd else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ff53f2081126a4dd6e912357a2a40eb8 else 0) else (if j = 758 then 0x803ff5a6c678d139da66e8d385fa263ce96 else 0)) else (if j < 761 then (if j = 759 then 0x803ff5cb036ed12ac610e7d355e61f4029e else 0) else (if j < 762 then (if j = 761 then 0x803ff51f577295dbd549e750a59220432d5 else 0) else (if j = 762 then 0x803ff44b4a62533d01aeded4f57a1a432bd else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 720 oHint uHint (720+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 720 oHint uHint (720+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 720 oHint uHint (720+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 720 oHint uHint (720+k)) 48 15 := by
  decide +kernel


theorem checked : Rows 720 721 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row720

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
