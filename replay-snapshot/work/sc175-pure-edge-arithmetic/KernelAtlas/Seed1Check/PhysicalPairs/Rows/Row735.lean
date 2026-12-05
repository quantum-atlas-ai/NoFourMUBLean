import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row735

private def oHint (j : Nat) : Nat := (if j < 764 then (if j = 763 then 0xcbb05ffda809dafcf949f31bb29148cf956 else 0) else (if j < 765 then (if j = 764 then 0xc06dcf39e9005c1c816aed9bb3197ebf156 else 0) else (if j = 765 then 0xba6eeffda3069b2bf595ef5833d955bbd8b else 0)))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff4da7887d96a0a1ee160c549d13d65f else 0) else (if j = 742 then 0x803ff4fa516c990b2e66db60f619c439a5c else 0)) else (if j < 752 then (if j = 743 then 0x803ff606b7819729edd8dbdf9531e63c27c else 0) else (if j < 755 then (if j = 752 then 0x803ff3ea977499fbd20ddf60b575c53be70 else 0) else (if j = 755 then 0x803ff47ab765555c1e3cd920959ddb3727d else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ff4aeec8713faade7e35e9501e83be7b else 0) else (if j = 758 then 0x803ff51a8f8012ea3672e11f55bde238e59 else 0)) else (if j < 761 then (if j = 759 then 0x803ff536d475927b2a1ae41bc5f1e539e72 else 0) else (if j < 762 then (if j = 761 then 0x803ff48f2478973c295de29d84f5db3e298 else 0) else (if j = 762 then 0x803ff3bf1b69149d45bce19c753de83ba98 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 735 oHint uHint (735+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 735 oHint uHint (735+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 735 oHint uHint (735+k)) 32 16 := by
  decide +kernel


theorem checked : Rows 735 736 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 (append_segment pass016 pass032))

end Row735

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
