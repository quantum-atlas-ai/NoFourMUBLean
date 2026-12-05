import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row775

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 780 then (if j < 779 then (if j = 778 then 0x803ff532bb66545b3a53e89c84f6143a25f else 0) else (if j = 779 then 0x803ff49b1a6c54cb9de2e3dcf40a233c292 else 0)) else (if j < 781 then (if j = 780 then 0x803ff506b07ed78a1e19ebdda43e143ee5a else 0) else (if j < 782 then (if j = 781 then 0x803ff5c2df69548a9624dedd746a3237e85 else 0) else (if j = 782 then 0x803ff5a2d57f581991e5e1dea3ae333ce7f else 0))))

private theorem pass000 :
    segment (fun k => checkPair 775 oHint uHint (775+k)) 0 8 := by
  decide +kernel


theorem checked : Rows 775 776 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using pass000

end Row775

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
