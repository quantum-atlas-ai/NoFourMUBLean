import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row763

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 779 then (if j < 767 then (if j = 766 then 0x803ef47eeb5d956baa48ffdfe18e443de69 else 0) else (if j < 778 then (if j = 767 then 0x803de4c2da6f5a1ae1e7ffdfe1563646662 else 0) else (if j = 778 then 0x803de4feb86bd65a9258ffdf52023b43246 else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0x803e64431c7196bb2ddfffdff0e64b42679 else 0) else (if j = 780 then 0x803d24e6a98399d96e1dffe0a16e3c48a3e else 0)) else (if j < 782 then (if j = 781 then 0x803fc566e46dd5ea2e27ffe0a0ee5d3c66f else 0) else (if j = 782 then 0x803ef54ed2851a1911e6ffe2104e5e42a65 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 763 oHint uHint (763+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 763 oHint uHint (763+k)) 16 4 := by
  decide +kernel


theorem checked : Rows 763 764 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 pass016)

end Row763

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
