import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row741

private def oHint (_ : Nat) : Nat := 0

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 741 oHint uHint (741+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 741 oHint uHint (741+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 741 oHint uHint (741+k)) 32 10 := by
  decide +kernel


theorem checked : Rows 741 742 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 (append_segment pass016 pass032))

end Row741

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
