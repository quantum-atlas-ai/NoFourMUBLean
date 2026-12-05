import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row740

private def oHint (j : Nat) : Nat := (if j < 772 then (if j < 765 then (if j < 764 then (if j = 763 then 0xc5b09ff1651e172cb986ffd652c54ac5194 else 0) else (if j = 764 then 0xbe6ebf65a511d84c8596ffd643097bb9981 else 0)) else (if j < 768 then (if j = 765 then 0xbaef5ffd6c16d81c11b2fc9363e55eb8da4 else 0) else (if j = 768 then 0xc8713ffd6327561ca577ee9842a549d3989 else 0))) else (if j < 776 then (if j < 773 then (if j = 772 then 0xc1708ffd761896ec5da2e9d663d558ca583 else 0) else (if j = 773 then 0xc5714ffd8622154c7d80e5d782f971d8d66 else 0)) else (if j < 777 then (if j = 776 then 0xc6b1df89951f953d1972ffd6a22982cdd5b else 0) else (if j = 777 then 0xbcf16efd593714ec9597ffd2833960c35a4 else 0))))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x803ff4ce6192d87a5206f2e0042a1a4320b else 0) else (if j = 742 then 0x803ff4ee3978d80b6e50eb60a4f60d3fa08 else 0)) else (if j < 752 then (if j = 743 then 0x803ff5faa18c963a3dbeecdee4122e42628 else 0) else (if j < 755 then (if j = 752 then 0x803ff3ce877f98ec31f1f2e014321040a1f else 0) else (if j = 755 then 0x803ff45aaa70543c821dec200456233be2e else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x803ff496dc90d2fb0dccf61d83e2304122a else 0) else (if j = 758 then 0x803ff5067c8b11da825af0de54d6263ee08 else 0)) else (if j < 761 then (if j = 759 then 0x803ff512c880113b99fdf4d97572193ee2b else 0) else (if j < 762 then (if j = 761 then 0x803ff4731782560c9940f6dcc3a22642e47 else 0) else (if j = 762 then 0x803ff38f1572135dc99cf81974a6173de58 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 740 oHint uHint (740+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 740 oHint uHint (740+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 740 oHint uHint (740+k)) 32 11 := by
  decide +kernel


theorem checked : Rows 740 741 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment pass000 (append_segment pass016 pass032))

end Row740

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
