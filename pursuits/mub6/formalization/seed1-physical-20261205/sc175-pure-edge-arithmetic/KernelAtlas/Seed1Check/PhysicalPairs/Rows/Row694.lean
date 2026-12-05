import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row694

private def oHint (j : Nat) : Nat := (if j < 717 then (if j < 714 then (if j = 713 then 0xc85abc4a7412f700f6a4d44ac866f6006f7 else 0) else (if j = 714 then 0xb4da9b32d20074b3fe30c14c39bec21ba9f else 0)) else (if j < 718 then (if j = 717 then 0xcb9f9be66c19f3117ec3cd0ff726e000725 else 0) else (if j < 723 then (if j = 718 then 0xc05e8ad2d20070e39a9fc5507802b70e6f5 else 0) else (if j = 723 then 0xc2e249df51006f235a87c4126766a30d71c else 0))))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 694 oHint uHint (694+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 694 oHint uHint (694+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 694 oHint uHint (694+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 694 oHint uHint (694+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 694 oHint uHint (694+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 694 oHint uHint (694+k)) 80 9 := by
  decide +kernel


theorem checked : Rows 694 695 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row694

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
