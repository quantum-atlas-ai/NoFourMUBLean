import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row289
private def orth (j : Nat) : Nat := (if j < 364 then (if j < 312 then (if j = 291 then 0x703ff61b514c5c31cbc32e387588fa6d7af else 0) else (if j < 330 then (if j = 312 then 0x87be13eb4d6e1a52a7b43bbff3fd645c73f else 0) else (if j = 330 then 0xd3f7159f6e4d8ffffcf741be351555e18f8 else 0))) else (if j < 381 then (if j < 374 then (if j = 364 then 0xcdf6851b594fd3effce54efdb4dcdde1d4e else 0) else (if j = 374 then 0xe7b13e7ce3361b4f7914ffd294dd05e390e else 0)) else (if j < 395 then (if j = 381 then 0x803f54bb6648daf26bff2cfca381688033a else 0) else (if j = 395 then 0xf1f0cee54334148ffceef01e654c47e8d1e else 0))))
private def unbiased (j : Nat) : Nat := (if j = 405 then 0x803ff3edbe9cad125b6eb5d8a7154fc3d7c else 0)

private theorem window0 : allNat 16 (fun d => checkPair 289 orth unbiased (289 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 289 orth unbiased (289 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 289 orth unbiased (289 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 289 orth unbiased (289 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 289 orth unbiased (289 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 289 orth unbiased (289 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 289 orth unbiased (289 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 7 (fun d => checkPair 289 orth unbiased (289 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 289 pass both released edge tests. -/
theorem checked : Rows 289 290 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
end Row289

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
