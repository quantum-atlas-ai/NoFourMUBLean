import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row250

private def orth (j : Nat) : Nat := (if j < 172 then (if j < 70 then (if j < 45 then (if j < 12 then (if j = 6 then 0xd724ffce74d920fb4d7fb9863d8bef4d06 else 0) else (if j = 12 then 0x1ff27ffd22500e2ee903e9e0d4bc80e6d02 else 0)) else (if j < 57 then (if j = 45 then 0x9480144b5b56535fd9104f3c34f106e3133 else 0) else (if j < 62 then (if j = 57 then 0x8b00138d20e511ff597356592ef50be58b7 else 0) else (if j = 62 then 0x840012f55bda0eaf2dcb6554be856edbca2 else 0)))) else (if j < 141 then (if j < 71 then (if j = 70 then 0xa04153a7615711affd41567dd4753ae7cd4 else 0) else (if j < 118 then (if j = 71 then 0x89c013c38867cdcfa1265cfbd33d55ed0f7 else 0) else (if j = 118 then 0x1f2feffd404b110e9cdfd85ec5e04ef2126 else 0))) else (if j < 145 then (if j = 141 then 0xd93b43e392617ff111ad567f415fdd694da else 0) else (if j < 168 then (if j = 145 then 0x17b27ffd3a51113f0caddc5b857455f0963 else 0) else (if j = 168 then 0xad0014538c7e9661979a403a7495204ebd9 else 0))))) else (if j < 270 then (if j < 236 then (if j < 182 then (if j = 172 then 0xa8c6748af063127ffd3c55bf245d6bbc545 else 0) else (if j < 225 then (if j = 182 then 0xc6c353e37ca09660bf75433ff5a10429be3 else 0) else (if j = 225 then 0x146b7fc4ed51d57e8ce2e45734d4bcffd0c else 0))) else (if j < 261 then (if j = 236 then 0xe534e5fb8840bd926187427ff31b885fd2b else 0) else (if j < 263 then (if j = 261 then 0x6f40137d2ce18f7ee1bf6854cdad36f888f else 0) else (if j = 263 then 0x8900138111d552df4db950525fcd31d7119 else 0)))) else (if j < 304 then (if j < 288 then (if j = 270 then 0x26f61ffd535b0a4eb0f2d8e454dc51e453e else 0) else (if j < 292 then (if j = 288 then 0x858013ab8e5ad24ef53c5e3764ad25f78e5 else 0) else (if j = 292 then 0x9c82930b3c684f3ffd6f643eb36582d54d6 else 0))) else (if j < 312 then (if j = 304 then 0x106d9ff51048969e90c4e1d4e60c8effd1c else 0) else (if j < 322 then (if j = 312 then 0x62c013991dce8dbeaa3e64cb6e2d6cf60e8 else 0) else (if j = 322 then 0x90020327375c52effd625e3fc41127d3115 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 381 then (if j < 353 then (if j < 57 then (if j = 45 then 0x800019f1af7c28a601dcab9666ee49841d9 else 0) else (if j < 172 then (if j = 57 then 0x800018f5997a2687460aac99a542338c201 else 0) else (if j = 172 then 0x80001926497da5537647ad52d74621909ea else 0))) else (if j < 368 then (if j < 354 then (if j = 353 then 0x800019a5e099164829e4a5584839c8869f7 else 0) else (if j = 354 then 0x8000191d659498b7f679a0588839af87e1b else 0)) else (if j < 373 then (if j = 368 then 0x8000166a0a659d5c05ef7261a85a37849bd else 0) else (if j = 373 then 0x800017f61e659ebb4592a214871238a8992 else 0)))) else (if j < 396 then (if j < 385 then (if j < 382 then (if j = 381 then 0x800019f66f77a0b5a1c3a122456e4b755dc else 0) else (if j = 382 then 0x800017aa53636038ce009de245fdac88618 else 0)) else (if j < 391 then (if j = 385 then 0x80001417009292d96e297d5d9886508ad96 else 0) else (if j = 391 then 0x803ff635d43eb72e14ae76cf1a5096fca19 else 0))) else (if j < 401 then (if j < 397 then (if j = 396 then 0x803ff932f1a10f7569ee7e54fa45cbc3550 else 0) else (if j = 397 then 0x803ff60dd3c5e09b58b5799ff55da777f3d else 0)) else (if j < 404 then (if j = 401 then 0x8000159cc6c32847127f8d1f6a899f751c1 else 0) else (if j = 404 then 0x803ff8c940868e0c2a8a6da9b6aafe80506 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 250 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 250 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 250 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 250 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 250 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 250 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 250 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 250 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 250 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 250 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 250 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 250 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 250 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 250 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 250 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 250 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 250 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 250 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 250 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 250 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 250 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 250 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 250 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 250 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 250 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 250 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 250. -/
theorem checked : Rows 250 251 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row250

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
