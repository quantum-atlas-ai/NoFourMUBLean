import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row698

private def oHint (j : Nat) : Nat := (if j < 717 then (if j < 714 then (if j = 713 then 0xccd7cb12b515b9d0ca87e580191f010630c else 0) else (if j = 714 then 0xb75839d72b0076742609ce433a9ec520aac else 0)) else (if j < 718 then (if j = 717 then 0xd3dd1b4a971a3660c6bde305d74ef70074d else 0) else (if j < 723 then (if j = 718 then 0xc59c79cb0f0073036691d7c7587ebe10f0e else 0) else (if j = 723 then 0xc7e0e8ef950070b3167ad6c997b2a80fb3c else 0))))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 698 oHint uHint (698+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 698 oHint uHint (698+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 698 oHint uHint (698+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 698 oHint uHint (698+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 698 oHint uHint (698+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 698 oHint uHint (698+k)) 80 5 := by
  decide +kernel


theorem checked : Rows 698 699 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row698

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
