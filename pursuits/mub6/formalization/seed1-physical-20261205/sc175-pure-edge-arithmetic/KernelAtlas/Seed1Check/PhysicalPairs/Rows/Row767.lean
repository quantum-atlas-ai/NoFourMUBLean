import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row767

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 772 then (if j < 770 then (if j < 769 then (if j = 768 then 0x803ffd35b545a1455e814d2ee6899dae1eb else 0) else (if j = 769 then 0x803fff45bf275ee4a6c54d6ff67199b31d2 else 0)) else (if j < 771 then (if j = 770 then 0x803ffcd9a14c1ca58ed44d702621a8b0ddb else 0) else (if j = 771 then 0x803ffc0d9360deb57aa352ee66558eb79d1 else 0))) else (if j < 776 then (if j < 775 then (if j = 772 then 0x803fff35dd1f5ef56e924aadc7159cb91b9 else 0) else (if j = 775 then 0x803ffe71ce45e0d3ea7d502dc69581b7de4 else 0)) else (if j < 777 then (if j = 776 then 0x803ffeb2002a1c64cab946ee96a5acb39e0 else 0) else (if j = 777 then 0x803fffae1d1de0f42a6b432d5725a5b05f6 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 767 oHint uHint (767+k)) 0 16 := by
  decide +kernel


theorem checked : Rows 767 768 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using pass000

end Row767

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
