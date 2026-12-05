import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row733

private def oHint (j : Nat) : Nat := (if j < 764 then (if j = 763 then 0xc5b11ffdc90edabca12ef3dba1356fd5172 else 0) else (if j < 765 then (if j = 764 then 0xbcaecf7208005bbc5151f25b81a59bc596e else 0) else (if j = 765 then 0xb4ef5ffdc5091afba580f1d802b975c019f else 0)))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803f451a878c188a49ebffdbb391ef4027c else 0) else (if j = 742 then 0x803ff5226471980b7e32fc9bb455e33a67c else 0)) else (if j < 752 then (if j = 743 then 0x803ff62acb85d62a4da0fe1a2376043d69a else 0) else (if j < 755 then (if j = 752 then 0x803ff412ab7918ec35d6ff9b83bde43da8c else 0) else (if j = 755 then 0x803ff496ce6a144c8e01f91b33f9fa39298 else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ef4f2f58ad35af9b4ffd9737e0440290 else 0) else (if j = 758 then 0x803f85469f8511fa7e3fffda5419fd3ba75 else 0)) else (if j < 761 then (if j = 759 then 0x803f6566e27a91ab81e4ffd714adf93da7f else 0) else (if j < 762 then (if j = 761 then 0x803f24db2c7c565c792dffd83375fa41eab else 0) else (if j = 762 then 0x803ff3f32b6c937db987fb980425f93fe9b else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 733 oHint uHint (733+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 733 oHint uHint (733+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 733 oHint uHint (733+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 733 oHint uHint (733+k)) 48 2 := by
  decide +kernel


theorem checked : Rows 733 734 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row733

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
