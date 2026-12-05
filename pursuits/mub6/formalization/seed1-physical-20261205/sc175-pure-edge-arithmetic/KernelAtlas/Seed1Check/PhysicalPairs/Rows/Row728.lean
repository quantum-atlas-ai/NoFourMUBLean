import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row728

private def oHint (j : Nat) : Nat := (if j < 768 then (if j < 764 then (if j = 763 then 0xc1f02fedfd005acc7d41e99a72d176d154e else 0) else (if j < 765 then (if j = 764 then 0xb3ecceba2f005c3bd171de5b0399a8bcd5e else 0) else (if j = 765 then 0xafee6fe1ea005b2b5d96e59793f97dbbd8f else 0))) else (if j < 772 then (if j = 768 then 0xc9f0dffdfd07d9fcc11ada1c02b583e4124 else 0) else (if j < 777 then (if j = 772 then 0xba2eef6a07005abbf978d219f43991ce549 else 0) else (if j = 777 then 0xbcb37ffdbd15d64cc95afad6224d70d5165 else 0))))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff502a18518c97624f81a93fa223de69 else 0) else (if j = 742 then 0x803ff51e7968185ab670f35a64ce1739a66 else 0)) else (if j < 752 then (if j = 743 then 0x803ff62ee07f567965daf418f3ea383c288 else 0) else (if j < 755 then (if j = 752 then 0x803ff402bf71596b660ff65a5436163c679 else 0) else (if j = 755 then 0x803ff492df62149bd23cf0d9d46e2b37687 else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ff4d31385536a2de6f9d853c2373ce84 else 0) else (if j = 758 then 0x803ff546b57d1229b27af6d9646e313a262 else 0)) else (if j < 761 then (if j = 759 then 0x803ff55ef872d1eab21ef517849a2d3be7b else 0) else (if j < 762 then (if j = 761 then 0x803ff4ab4d7756cbc154fa16d3be2c3e6a2 else 0) else (if j = 762 then 0x803ff3c7446693fd0db3ef58d40a2b3d69f else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 728 oHint uHint (728+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 728 oHint uHint (728+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 728 oHint uHint (728+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 728 oHint uHint (728+k)) 48 7 := by
  decide +kernel


theorem checked : Rows 728 729 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row728

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
