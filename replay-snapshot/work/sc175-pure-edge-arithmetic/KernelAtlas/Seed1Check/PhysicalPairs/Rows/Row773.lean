import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row773

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j = 779 then 0x803ff413296b184b55d4caddf3a5d55d2cb else 0)

private theorem pass000 :
    segment (fun k => checkPair 773 oHint uHint (773+k)) 0 10 := by
  decide +kernel


theorem checked : Rows 773 774 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using pass000

end Row773

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
