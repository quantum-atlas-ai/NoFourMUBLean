import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row699

private def oHint (j : Nat) : Nat := (if j < 717 then (if j < 714 then (if j = 713 then 0xd299fbf2c306f8b006bee44766cefe03b3d else 0) else (if j = 714 then 0xb55a7a67130073b4122cc88a08cab327abf else 0)) else (if j < 718 then (if j = 717 then 0xd89f4bc6a11075203ef0dd8dd542ee0076f else 0) else (if j < 723 then (if j = 718 then 0xc3de3a3afe0070d34eaccf4ed6ceb018316 else 0) else (if j = 723 then 0xc82269477d006ef2eaa1d01175f69b1533f else 0))))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 699 oHint uHint (699+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 699 oHint uHint (699+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 699 oHint uHint (699+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 699 oHint uHint (699+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 699 oHint uHint (699+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 699 oHint uHint (699+k)) 80 4 := by
  decide +kernel


theorem checked : Rows 699 700 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row699

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
