import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row708

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 773 then (if j < 750 then (if j = 746 then 0x8030fba401a81bfa4a20869b680d2cc39fa else 0) else (if j < 766 then (if j = 750 then 0x802e6ffc1554e11902438d9c18592fb85da else 0) else (if j = 766 then 0x800014fa8551242a063762651671f896e41 else 0))) else (if j < 774 then (if j = 773 then 0x803b34665b71d5af559d7b57c7cd3cffd75 else 0) else (if j < 779 then (if j = 774 then 0x803b634a1e87573f81a87b1897a154ffd5b else 0) else (if j = 779 then 0x800014aa9b60259a0de061253679f693251 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 708 oHint uHint (708+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 708 oHint uHint (708+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 708 oHint uHint (708+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 708 oHint uHint (708+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 708 oHint uHint (708+k)) 64 11 := by
  decide +kernel


theorem checked : Rows 708 709 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row708

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
