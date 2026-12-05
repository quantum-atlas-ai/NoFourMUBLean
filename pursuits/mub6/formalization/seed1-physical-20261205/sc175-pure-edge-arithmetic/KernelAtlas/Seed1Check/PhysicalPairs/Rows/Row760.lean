import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row760

private def oHint (_ : Nat) : Nat := 0

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 760 oHint uHint (760+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 760 oHint uHint (760+k)) 16 7 := by
  decide +kernel


theorem checked : Rows 760 761 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 pass016)

end Row760

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
