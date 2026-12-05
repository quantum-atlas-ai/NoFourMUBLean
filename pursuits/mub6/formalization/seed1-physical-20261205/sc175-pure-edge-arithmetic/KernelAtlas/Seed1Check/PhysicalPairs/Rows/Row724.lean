import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row724

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff582a87a17e9ce21c4d607d1fb40aa2 else 0) else (if j = 742 then 0x803ff592835d17bb0e68c1961885f43b69d else 0)) else (if j < 752 then (if j = 743 then 0x803ff69ee67415b9a9debf5497c2123fec0 else 0) else (if j < 755 then (if j = 752 then 0x803ff48ec46618aba212c215f811ef3f2b3 else 0) else (if j = 755 then 0x803ff512e257542bf243bc95b836073a2bf else 0)))) else (if j < 761 then (if j < 758 then (if j = 757 then 0x803ff557147ad29a61edc594578a0e40abb else 0) else (if j < 759 then (if j = 758 then 0x803ff5babb72d17a0276c71597fa0c3c296 else 0) else (if j = 759 then 0x803ff5e2f768916ada25cad517a2063f2a2 else 0))) else (if j < 762 then (if j = 761 then 0x803ff53b4a6c560bd566c252f7a20243ada else 0) else (if j < 778 then (if j = 762 then 0x803ff4733b5cd38cddccc41687160141ec6 else 0) else (if j = 778 then 0x8000167e7c4325b9a6176363667e579a5e4 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 724 oHint uHint (724+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 724 oHint uHint (724+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 724 oHint uHint (724+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 724 oHint uHint (724+k)) 48 11 := by
  decide +kernel


theorem checked : Rows 724 725 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row724

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
