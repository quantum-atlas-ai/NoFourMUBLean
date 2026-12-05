import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row778

private def oHint (_ : Nat) : Nat := 0

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 778 oHint uHint (778+k)) 0 5 := by
  decide +kernel


theorem checked : Rows 778 779 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using pass000

end Row778

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
