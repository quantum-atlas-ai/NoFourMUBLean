import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row770

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 780 then (if j < 779 then (if j = 778 then 0x803ff506e15ed6bac64cd119d535d3542b5 else 0) else (if j = 779 then 0x803ff45f4064d74b39dbcb9a1465e155ee8 else 0)) else (if j < 781 then (if j = 780 then 0x803ff4e2d877d9f9a20fd29af491d059eb2 else 0) else (if j = 781 then 0x803ff5970561570a221dc69a84b5f2522db else 0)))

private theorem pass000 :
    segment (fun k => checkPair 770 oHint uHint (770+k)) 0 13 := by
  decide +kernel


theorem checked : Rows 770 771 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using pass000

end Row770

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
