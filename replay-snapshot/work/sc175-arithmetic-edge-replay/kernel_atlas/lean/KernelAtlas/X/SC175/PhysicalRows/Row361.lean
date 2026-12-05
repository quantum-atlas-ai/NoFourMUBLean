import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row361

private def orth (j : Nat) : Nat := (if j < 207 then (if j < 52 then (if j < 28 then (if j = 3 then 0x944234c926ce5853abff47553f3cec59b70 else 0) else (if j < 50 then (if j = 28 then 0x7f4094ed22d2d3d473ff4013fee5334bfa5 else 0) else (if j = 50 then 0x7d40130fd34d10653fe1507b559159227c4 else 0))) else (if j < 121 then (if j < 101 then (if j = 52 then 0x9740f4890bd955247bff4a14ef090e427b1 else 0) else (if j = 101 then 0xa7045d8ea467a7387ff2c937517e74b3bf else 0)) else (if j < 140 then (if j = 121 then 0xa6c0164db0db92ce9c7c41935f34c9ea986 else 0) else (if j = 140 then 0x15b2858d2654758343ff3711158fa561f85 else 0)))) else (if j < 242 then (if j < 227 then (if j = 207 then 0x90c4b48160c016646fff54d1ef6d2f58b23 else 0) else (if j < 232 then (if j = 227 then 0x77026d91449b732f7df2e5623df9057bff else 0) else (if j = 232 then 0x8a8013e3ba4653644fec4b7d662cfa37f99 else 0))) else (if j < 293 then (if j < 244 then (if j = 242 then 0x2136b3790d5cf9f413ff2291c813c353745 else 0) else (if j = 244 then 0x9ac0636fff5b143247e74db778f515113bd else 0)) else (if j < 356 then (if j = 293 then 0x7981932fef4c9184cfc94a77a6755d18fff else 0) else (if j = 356 then 0x9a83145d4cc555a4bfff5dd1ff393c49b3a else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 255 then (if j < 241 then (if j < 227 then (if j = 140 then 0x800018367488dd18457b7c6905897f9125a else 0) else (if j = 227 then 0x800017ae22991ad82dd77b26d641979123c else 0)) else (if j < 242 then (if j = 241 then 0x8000179e2c6ddc184e61552b3365dd92af9 else 0) else (if j < 244 then (if j = 242 then 0x800019467d615d2a19568e693471798aa76 else 0) else (if j = 244 then 0x80001a2d716265a9b9b26ce1f41608ace6d else 0)))) else (if j < 392 then (if j < 348 then (if j = 255 then 0x8000154e535866d9024b62a4e5764f8ae52 else 0) else (if j < 385 then (if j = 348 then 0x803ffa19c28de6076d455edd64d2af72f01 else 0) else (if j = 385 then 0x803ff1ca67789208cff189da038e923b3da else 0))) else (if j < 399 then (if j = 392 then 0x803ff9ea5140e703fac43d1a2a15d8b862c else 0) else (if j < 404 then (if j = 399 then 0x800019222d5ca335be7883a5d48a396a691 else 0) else (if j = 404 then 0x8000151de98d99dbca0b75a208ce7b6cda9 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 361 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 361 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 361 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 361 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 361 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 361 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 361 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 361 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 361 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 361 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 361 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 361 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 361 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 361 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 361 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 361 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 361 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 361 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 361 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 361 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 361 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 361 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 361 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 361 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 361 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 361 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 361. -/
theorem checked : Rows 361 362 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row361

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
