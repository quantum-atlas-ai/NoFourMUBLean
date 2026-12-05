import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row734

private def oHint (j : Nat) : Nat := (if j < 764 then (if j = 763 then 0xc7f2bfa9a513982d554fffd911ed5acf567 else 0) else (if j < 765 then (if j = 764 then 0xc0b0af35e504993d2165ffd9123589c3158 else 0) else (if j = 765 then 0xb9315fd5a40bd86c7994ffd5532563be98d else 0)))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff52e7c8b57ea2606dc1b85b60b47648 else 0) else (if j = 742 then 0x803ff54a546f979b5651d61ba68a0143245 else 0)) else (if j < 752 then (if j = 743 then 0x803ff656bc84d5aa11bfd61a35aa2046e65 else 0) else (if j < 755 then (if j = 752 then 0x803ff42e9e77587c0df4da9b85da004565a else 0) else (if j = 755 then 0x803ff4bac06813bc5e23d41b660a1540a68 else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ff4faf38a125ad9cede99656e2046663 else 0) else (if j = 758 then 0x803ff5669483913a5e5cdcda262e1942e41 else 0)) else (if j < 761 then (if j = 759 then 0x803ff57adb7890cb6203e357065a1043258 else 0) else (if j < 762 then (if j = 761 then 0x803ff4db2c7b15ac6143dd18655e1448e81 else 0) else (if j = 762 then 0x803ff3ff256ad2fd85a6e258159a0b43e7f else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 734 oHint uHint (734+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 734 oHint uHint (734+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 734 oHint uHint (734+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 734 oHint uHint (734+k)) 48 1 := by
  decide +kernel


theorem checked : Rows 734 735 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row734

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
