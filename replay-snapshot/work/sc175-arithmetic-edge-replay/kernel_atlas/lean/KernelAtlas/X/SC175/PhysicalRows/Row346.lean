import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row346

private def orth (j : Nat) : Nat := (if j < 189 then (if j < 85 then (if j < 23 then (if j < 18 then (if j = 11 then 0xf1b2dfb0cdffcfd4d915ee524f7d85408bd else 0) else (if j = 18 then 0x89c01ef5963bd2ceace7f789263d5bdd132 else 0)) else (if j < 24 then (if j = 23 then 0x60c08ffd444075a4f126e4cf552fda4992d else 0) else (if j < 79 then (if j = 24 then 0x81c01eedb14015cd9cd2e30b86293fda989 else 0) else (if j = 79 then 0x253912998f4c36d4bfff71151417ce29f72 else 0)))) else (if j < 135 then (if j < 86 then (if j = 85 then 0xf9708f5888fc1134bd70ffd59e8d3050c93 else 0) else (if j < 120 then (if j = 86 then 0x6402cffd20483425d90ad453b4f3fe3ed3f else 0) else (if j = 120 then 0x7e001f752e3f38e56d12f2d1958bb33fd09 else 0))) else (if j < 159 then (if j = 135 then 0xdeb27ef4f4ffd414d0dcdad22e760c52083 else 0) else (if j < 174 then (if j = 159 then 0x7f001ee156490fce3544ea90c4f961ec0fa else 0) else (if j = 174 then 0x73c01fd5573af4363cf8d8d1361fd234961 else 0))))) else (if j < 278 then (if j < 215 then (if j < 205 then (if j = 189 then 0x377ac3d97f39364513ff929663e31c2d388 else 0) else (if j = 205 then 0x6f001ed14b42d47da147cc50056187eed34 else 0)) else (if j < 221 then (if j = 215 then 0xe8edde7ce1ffd134ed34fc51ddb99457891 else 0) else (if j < 256 then (if j = 221 then 0x3fc5c15bb44635484d7842b863abff49163 else 0) else (if j = 256 then 0x5500117fce4778375d5b51fda36fb443541 else 0)))) else (if j < 308 then (if j < 284 then (if j = 278 then 0xdef3cea4c9ffd59538e8e556fd25de5e05b else 0) else (if j < 307 then (if j = 284 then 0x73801f010c4e78954d1ef25374ef744ed16 else 0) else (if j = 307 then 0xdcf06eace0ffd693f50fe2141d4a006a83c else 0))) else (if j < 311 then (if j = 308 then 0x86c01f39c83cd00e08f5e4d1a4ecf4f9141 else 0) else (if j < 380 then (if j = 311 then 0x73001f755a3a38b62ccbf00d760fa935168 else 0) else (if j = 380 then 0x58430ffd6440b21608f8ca0fb58bf93dd8b else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 330 then (if j < 174 then (if j < 135 then (if j < 85 then (if j = 18 then 0x8000182a0b7ae1d6963e8521ca41905d63b else 0) else (if j = 85 then 0x8000175dcf6669d8620c7ee078fdb16fe4f else 0)) else (if j < 159 then (if j = 135 then 0x8000169e7679d7f8c64b8e9d19014a7469a else 0) else (if j = 159 then 0x8000172d9d971d7802658be02abd7858249 else 0))) else (if j < 297 then (if j < 284 then (if j = 174 then 0x800015b63c7a5ca9824586a0aa01367e22d else 0) else (if j = 284 then 0x8000173dfea1d7779e4d7d208a915f70640 else 0)) else (if j < 307 then (if j = 297 then 0x803ff7d228745d28de0b926de8edaa5599e else 0) else (if j < 314 then (if j = 307 then 0x800016f281589ef726aa861d78d55c71eb8 else 0) else (if j = 314 then 0x8000166e6c8ed9768e8484a6a9f5765ca20 else 0))))) else (if j < 379 then (if j < 349 then (if j < 341 then (if j = 330 then 0x803ff612ca72a1b72603bdd5081d61a05d0 else 0) else (if j = 341 then 0x80001a4974879ef8e9b3a619da1d2b7f61c else 0)) else (if j < 369 then (if j = 349 then 0x80001a81f67f5746ba4aac576a8d396ce49 else 0) else (if j < 373 then (if j = 369 then 0x8000191a43695a5826249a6189795787daa else 0) else (if j = 373 then 0x803ff3da8762e769123ec599ec4d72435b9 else 0)))) else (if j < 396 then (if j < 391 then (if j = 379 then 0x80001a9a7f4b249881468022f92a2d62dcf else 0) else (if j = 391 then 0x80001a559934b1f7d5ec9295d67a1c8ea64 else 0)) else (if j < 400 then (if j = 396 then 0x800019e62fa3955911308f20a9d56a8a5b3 else 0) else (if j < 403 then (if j = 400 then 0x8000173da66b2da9c19599d607c5b689e6b else 0) else (if j = 403 then 0x803ff4ff688ce233b615bed2c7359db1da8 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 346 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 346 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 346 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 346 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 346 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 346 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 346 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 346 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 346 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 346 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 346 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 346 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 346 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 346 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 346 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 346 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 346 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 346 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 346 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 346 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 346 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 346 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 346 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 346 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 346 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 346 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 346. -/
theorem checked : Rows 346 347 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row346

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
