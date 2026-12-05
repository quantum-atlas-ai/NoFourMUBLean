import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row759

private def oHint (_ : Nat) : Nat := 0

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 759 oHint uHint (759+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 759 oHint uHint (759+k)) 16 8 := by
  decide +kernel


theorem checked : Rows 759 760 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 pass016)

end Row759

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
