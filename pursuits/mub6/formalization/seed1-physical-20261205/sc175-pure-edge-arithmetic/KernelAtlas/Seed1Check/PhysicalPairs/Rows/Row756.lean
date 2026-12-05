import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row756

private def oHint (_ : Nat) : Nat := 0

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 756 oHint uHint (756+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 756 oHint uHint (756+k)) 16 11 := by
  decide +kernel


theorem checked : Rows 756 757 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 pass016)

end Row756

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
