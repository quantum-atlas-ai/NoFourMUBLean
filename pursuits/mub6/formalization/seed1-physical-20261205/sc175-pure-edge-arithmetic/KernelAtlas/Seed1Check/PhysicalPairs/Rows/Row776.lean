import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row776

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 780 then (if j < 779 then (if j = 778 then 0x803ff49eca67d72afa47ed1fa331cd4869b else 0) else (if j = 779 then 0x803ff403236c17db55e2e9601241de49ecd else 0)) else (if j < 781 then (if j = 780 then 0x803ff46ec07eda49f210efa0e279cc4da98 else 0) else (if j = 781 then 0x803ff526ee69179a561ee460e281ec462c0 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 776 oHint uHint (776+k)) 0 7 := by
  decide +kernel


theorem checked : Rows 776 777 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using pass000

end Row776

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
