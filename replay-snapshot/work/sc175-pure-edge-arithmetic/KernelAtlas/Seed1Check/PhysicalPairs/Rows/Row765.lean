import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row765

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 779 then (if j < 767 then (if j = 766 then 0x8033d55e8d6e99eab21dffe41036484aa42 else 0) else (if j < 778 then (if j = 767 then 0x8033558a8079dcea2de3ffe4101a404f63e else 0) else (if j = 778 then 0x803375aa6c779a79f62dffe3b08a414da2d else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0x8032f552a67b5afa51dcfca400064c4e649 else 0) else (if j = 780 then 0x803305966086dce9360affe4802a4350e28 else 0)) else (if j < 782 then (if j = 781 then 0x803326167c799ab9a608fb24e006544c241 else 0) else (if j = 782 then 0x8031d61e69875d88ede4f5a580065251a38 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 765 oHint uHint (765+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 765 oHint uHint (765+k)) 16 2 := by
  decide +kernel


theorem checked : Rows 765 766 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 pass016)

end Row765

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
