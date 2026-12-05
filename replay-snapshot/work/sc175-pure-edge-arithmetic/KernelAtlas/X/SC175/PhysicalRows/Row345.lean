import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row345

private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 165 then (if j < 56 then (if j = 44 then 0x800019af8199d7d33d61a1ba0a155027568 else 0) else (if j < 112 then (if j = 56 then 0x803cd1609fcb643a330ca7e52e2c94006ef else 0) else (if j = 112 then 0x80001a7e0656d457eec2a7e9e8913655a14 else 0))) else (if j < 333 then (if j < 310 then (if j = 165 then 0x803dbbcc73167539e676ec653a72d20048d else 0) else (if j = 310 then 0x803ff23c4cc9a758cb59a3653e9c6b092ea else 0)) else (if j < 357 then (if j = 333 then 0x80001a7d89769e582e0e945bb83e73725a9 else 0) else (if j = 357 then 0x803ffaa1013d7da7c997f4e0f8f2c8148c9 else 0)))) else (if j < 398 then (if j < 382 then (if j < 371 then (if j = 365 then 0x803ff07ea50ca5ab1bead0e396c52e17348 else 0) else (if j = 371 then 0x80001672559ce166a9db73e5e8a1ef89d94 else 0)) else (if j < 383 then (if j = 382 then 0x803ff2b4f4d061b6d74f869e8d54c02e331 else 0) else (if j = 383 then 0x803ff5d2d94350cf5dc25bf9e5c94eb994d else 0))) else (if j < 404 then (if j < 401 then (if j = 398 then 0x803c5fcdd654927c1cb7ffda55fd1553e79 else 0) else (if j = 401 then 0x800019e1f5a41433f6c393258aed1e3f686 else 0)) else (if j < 406 then (if j = 404 then 0x803ffdfc8d9b8a197a87d9b4971536564fd else 0) else (if j = 406 then 0x802adcdd8796801cb9b9bda6c92168425e5 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 345 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 345 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 345 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 345 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 345 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 345 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 345 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 345 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 345 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 345 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 345 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 345 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 345 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 345 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 345 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 345 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 345 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 345 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 345 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 345 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 345 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 345 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 345 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 345 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 345 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 345 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 345. -/
theorem checked : Rows 345 346 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row345

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
