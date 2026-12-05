import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row737

private def oHint (j : Nat) : Nat := (if j < 764 then (if j = 763 then 0xd1f1bf15be089a7e3d2bffdb525549d1931 else 0) else (if j < 765 then (if j = 764 then 0xc52ece5a00005bdd954ef61b72f982c1933 else 0) else (if j = 765 then 0xc070ef85b6005a0d357eff9733754cbfd6d else 0)))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 752 then (if j < 742 then (if j = 741 then 0x803ff522838259a9b229bc9db6e9d153263 else 0) else (if j = 742 then 0x803ff5425b66194ae674b81dc7b1c74e65e else 0)) else (if j < 755 then (if j = 752 then 0x803ff426a26e5a3b861bbb5d9715c450a77 else 0) else (if j = 755 then 0x803ff4b6c15e958bd64fb51d673ddb4ba85 else 0))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ff4eaf881d42a51f4be5ba699e751a81 else 0) else (if j = 758 then 0x803ff55e997a5309e680be9c7739e54d65c else 0)) else (if j < 761 then (if j = 759 then 0x803ff576de6f52aad22cc5d9c715e84ba78 else 0) else (if j < 762 then (if j = 761 then 0x803ff4c73173178bd16abbda969dd9542a1 else 0) else (if j = 762 then 0x803ff3f32762d4ccedd1c45aa659e44b6a7 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 737 oHint uHint (737+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 737 oHint uHint (737+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 737 oHint uHint (737+k)) 32 14 := by
  decide +kernel


theorem checked : Rows 737 738 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 (append_segment pass016 pass032))

end Row737

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
