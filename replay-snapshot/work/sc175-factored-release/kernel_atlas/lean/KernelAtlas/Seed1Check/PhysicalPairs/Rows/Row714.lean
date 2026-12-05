import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row714

private def oHint (j : Nat) : Nat := (if j < 747 then (if j < 746 then (if j = 745 then 0x4ddeeb75af57e6c326e2ba2d8006d03ee86 else 0) else (if j = 746 then 0x49e1d72f2e4623a45ea3e3e1e006b4302ed else 0)) else (if j < 748 then (if j = 747 then 0x4d9f6ead3c3c26b29b17a0354006a549275 else 0) else (if j = 748 then 0x49e067c74e3366141290f89e0006d126ae3 else 0)))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 714 oHint uHint (714+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 714 oHint uHint (714+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 714 oHint uHint (714+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 714 oHint uHint (714+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 714 oHint uHint (714+k)) 64 5 := by
  decide +kernel


theorem checked : Rows 714 715 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row714

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
