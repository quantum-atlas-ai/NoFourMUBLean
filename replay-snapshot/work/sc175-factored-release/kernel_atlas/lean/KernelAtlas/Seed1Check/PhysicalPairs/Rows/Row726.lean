import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row726

private def oHint (j : Nat) : Nat := (if j = 765 then 0xb7717f29fa0059cced68f856a2f175c457c else 0)

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff576a482d839c601c514a6c60859e88 else 0) else (if j = 742 then 0x803ff5867e6697eb024bc0d477960154e84 else 0)) else (if j < 752 then (if j = 743 then 0x803ff692e37c9629a9bdbed346ba1f592a4 else 0) else (if j < 755 then (if j = 752 then 0x803ff46ec56e98dbb5f0c2d47701fd57e9a else 0) else (if j = 755 then 0x803ff4f2e65f142c0623bd1437321452aa8 else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ff53b158252da75cdc692d67a1d58ea2 else 0) else (if j = 758 then 0x803ff5a6b97b519a0259c793c70e195467e else 0)) else (if j < 761 then (if j = 759 then 0x803ff5befa70916af604ce92a6e2115328d else 0) else (if j < 762 then (if j = 761 then 0x803ff51b4c73563bf946c3d1968a125b6c0 else 0) else (if j = 762 then 0x803ff4434162d37d0dadca94564209536b5 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 726 oHint uHint (726+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 726 oHint uHint (726+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 726 oHint uHint (726+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 726 oHint uHint (726+k)) 48 9 := by
  decide +kernel


theorem checked : Rows 726 727 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row726

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
