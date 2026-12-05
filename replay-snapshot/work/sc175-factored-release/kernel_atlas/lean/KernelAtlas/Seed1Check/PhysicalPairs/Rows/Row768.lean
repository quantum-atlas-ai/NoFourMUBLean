import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row768

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 779 then (if j = 778 then 0x803ff50eca64d5ea9660d55af4f21d51a5f else 0) else (if j = 779 then 0x803ff457306b168b19e7d1db53f62a52699 else 0))

private theorem pass000 :
    segment (fun k => checkPair 768 oHint uHint (768+k)) 0 15 := by
  decide +kernel


theorem checked : Rows 768 769 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using pass000

end Row768

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
