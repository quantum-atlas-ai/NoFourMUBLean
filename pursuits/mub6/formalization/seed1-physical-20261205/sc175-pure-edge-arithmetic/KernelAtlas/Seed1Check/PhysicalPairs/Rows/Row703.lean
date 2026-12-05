import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row703

private def oHint (j : Nat) : Nat := (if j < 714 then (if j = 713 then 0xce1d6ce29907b3d006f1c215f4c2d115f44 else 0) else (if j < 723 then (if j = 714 then 0xb35dcbbec7007013ba6eaed656da8b35ecd else 0) else (if j = 723 then 0xc6a449ef57006c92c6c7b31c14a28321f45 else 0)))

private def uHint (j : Nat) : Nat := (if j < 709 then (if j = 708 then 0x803ff7cd5d82873fee4c6a86bca97feb990 else 0) else (if j = 709 then 0x803ff6f13f7f8dcfd2486ac78c915ff318b else 0))

private theorem pass000 :
    segment (fun k => checkPair 703 oHint uHint (703+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 703 oHint uHint (703+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 703 oHint uHint (703+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 703 oHint uHint (703+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 703 oHint uHint (703+k)) 64 16 := by
  decide +kernel


theorem checked : Rows 703 704 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row703

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
