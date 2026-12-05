import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row700

private def oHint (j : Nat) : Nat := (if j < 718 then (if j < 714 then (if j = 713 then 0xcdda8c22be0b36a03ebbe905c6cf0800746 else 0) else (if j = 714 then 0xb29b5a97160072142e31cdc8c8b6b225acb else 0)) else (if j < 723 then (if j = 718 then 0xc19e9a4f0c006f537aa8d1ccf6dab81472c else 0) else (if j = 723 then 0xc562b9279b006d833290d0cec62ea11235e else 0)))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 700 oHint uHint (700+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 700 oHint uHint (700+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 700 oHint uHint (700+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 700 oHint uHint (700+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 700 oHint uHint (700+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 700 oHint uHint (700+k)) 80 3 := by
  decide +kernel


theorem checked : Rows 700 701 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row700

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
