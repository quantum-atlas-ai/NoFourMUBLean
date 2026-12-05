import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row777

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 779 then (if j = 778 then 0x803ff462ba70d6fada4bfa61429a143fa4c else 0) else (if j = 779 then 0x803ff3d30a73181af9fdf961e176263f680 else 0))

private theorem pass000 :
    segment (fun k => checkPair 777 oHint uHint (777+k)) 0 6 := by
  decide +kernel


theorem checked : Rows 777 778 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using pass000

end Row777

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
