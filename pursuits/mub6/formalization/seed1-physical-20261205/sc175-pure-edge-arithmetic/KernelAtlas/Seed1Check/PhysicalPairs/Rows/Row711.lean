import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row711

private def oHint (j : Nat) : Nat := (if j < 739 then (if j = 731 then 0x432e5f85cd005b2c9d82e81c32c983c2560 else 0) else (if j = 739 then 0x28726ffdd50f576de10bf91b30e976e452e else 0))

private def uHint (j : Nat) : Nat := (if j < 779 then (if j < 767 then (if j = 766 then 0x803ff5030652d3fbba47d1d735862e46aa3 else 0) else (if j < 778 then (if j = 767 then 0x803ff532fe64184b11e2d516f52a1e4e2a2 else 0) else (if j = 778 then 0x803ff566db60946ace55d7d6c5ae2749a82 else 0))) else (if j < 780 then (if j = 779 then 0x803ff4bf3c6754fb3ddfd21704de334bab7 else 0) else (if j < 781 then (if j = 780 then 0x803ff546d379d799a618d9d7c506254ea7e else 0) else (if j = 781 then 0x803ff5f70164149a2625cd97553645472aa else 0))))

private theorem pass000 :
    segment (fun k => checkPair 711 oHint uHint (711+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 711 oHint uHint (711+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 711 oHint uHint (711+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 711 oHint uHint (711+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 711 oHint uHint (711+k)) 64 8 := by
  decide +kernel


theorem checked : Rows 711 712 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row711

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
