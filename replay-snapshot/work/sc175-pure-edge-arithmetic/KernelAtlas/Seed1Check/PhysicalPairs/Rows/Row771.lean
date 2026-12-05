import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row771

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j = 779 then 0x803ff4bb2667d58b9dd2be9955aa0154aba else 0)

private theorem pass000 :
    segment (fun k => checkPair 771 oHint uHint (771+k)) 0 12 := by
  decide +kernel


theorem checked : Rows 771 772 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using pass000

end Row771

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
