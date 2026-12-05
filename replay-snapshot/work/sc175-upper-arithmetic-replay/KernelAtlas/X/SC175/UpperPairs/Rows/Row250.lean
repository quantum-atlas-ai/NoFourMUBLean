import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row250
private def orth (j : Nat) : Nat := (if j < 292 then (if j < 270 then (if j < 263 then (if j = 261 then 0x6f40137d2ce18f7ee1bf6854cdad36f888f else 0) else (if j = 263 then 0x8900138111d552df4db950525fcd31d7119 else 0)) else (if j < 288 then (if j = 270 then 0x26f61ffd535b0a4eb0f2d8e454dc51e453e else 0) else (if j = 288 then 0x858013ab8e5ad24ef53c5e3764ad25f78e5 else 0))) else (if j < 312 then (if j < 304 then (if j = 292 then 0x9c82930b3c684f3ffd6f643eb36582d54d6 else 0) else (if j = 304 then 0x106d9ff51048969e90c4e1d4e60c8effd1c else 0)) else (if j < 322 then (if j = 312 then 0x62c013991dce8dbeaa3e64cb6e2d6cf60e8 else 0) else (if j = 322 then 0x90020327375c52effd625e3fc41127d3115 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 373 then (if j < 354 then (if j = 353 then 0x800019a5e099164829e4a5584839c8869f7 else 0) else (if j < 368 then (if j = 354 then 0x8000191d659498b7f679a0588839af87e1b else 0) else (if j = 368 then 0x8000166a0a659d5c05ef7261a85a37849bd else 0))) else (if j < 381 then (if j = 373 then 0x800017f61e659ebb4592a214871238a8992 else 0) else (if j < 382 then (if j = 381 then 0x800019f66f77a0b5a1c3a122456e4b755dc else 0) else (if j = 382 then 0x800017aa53636038ce009de245fdac88618 else 0)))) else (if j < 397 then (if j < 391 then (if j = 385 then 0x80001417009292d96e297d5d9886508ad96 else 0) else (if j < 396 then (if j = 391 then 0x803ff635d43eb72e14ae76cf1a5096fca19 else 0) else (if j = 396 then 0x803ff932f1a10f7569ee7e54fa45cbc3550 else 0))) else (if j < 401 then (if j = 397 then 0x803ff60dd3c5e09b58b5799ff55da777f3d else 0) else (if j < 404 then (if j = 401 then 0x8000159cc6c32847127f8d1f6a899f751c1 else 0) else (if j = 404 then 0x803ff8c940868e0c2a8a6da9b6aafe80506 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 250 orth unbiased (250 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 250 orth unbiased (250 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 250 orth unbiased (250 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 250 orth unbiased (250 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 250 orth unbiased (250 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 250 orth unbiased (250 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 250 orth unbiased (250 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 250 orth unbiased (250 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 250 orth unbiased (250 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 14 (fun d => checkPair 250 orth unbiased (250 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 250 pass both released edge tests. -/
theorem checked : Rows 250 251 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
end Row250

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
