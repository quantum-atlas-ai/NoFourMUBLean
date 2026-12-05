import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row244

private def orth (j : Nat) : Nat := (if j < 189 then (if j < 113 then (if j < 60 then (if j < 24 then (if j < 23 then (if j = 18 then 0xe87b344fe55a105f54c531bb145176ffd00 else 0) else (if j = 23 then 0xf1af04af8548fff3b54133b822eb8c81564 else 0)) else (if j < 30 then (if j = 24 then 0xecbc53d7ff50cfefccd83f7ff2c918ff13f else 0) else (if j = 30 then 0x8f8013175a8b54240f6f547e22fdac44f50 else 0))) else (if j < 86 then (if j < 79 then (if j = 60 then 0x8cc014c7767450c25fe438bad39187503c7 else 0) else (if j = 79 then 0x86fff5bd2bde533d9555631adcc13adb8ef else 0)) else (if j < 96 then (if j = 86 then 0xf531f52386547f9305274536f293ff64d46 else 0) else (if j = 96 then 0x67c014134d975423174a4dfc25355f2dfa4 else 0)))) else (if j < 139 then (if j < 120 then (if j < 116 then (if j = 113 then 0x7abfaffd1863938d44d2cb5a169495f3d2a else 0) else (if j = 116 then 0x8bbe8ffcc36ace3db942e2dbc47d0fe84ea else 0)) else (if j < 125 then (if j = 120 then 0xecf704fb833f7ff4612b2ff4b3a7b47a56f else 0) else (if j = 125 then 0x8480146f6c6c5403bf994ef4b3b962603aa else 0))) else (if j < 159 then (if j < 156 then (if j = 139 then 0x89bff53534c6ccdd9a32630d0d3da4e2d26 else 0) else (if j = 156 then 0x80ffffc8ae61178e58ceef12740113fa91f else 0)) else (if j < 161 then (if j = 159 then 0xe3f503afc56b909d99335131d459abffcdf else 0) else (if j < 174 then (if j = 161 then 0x823fff8928740d2c952fcd5ff5accfdbd22 else 0) else (if j = 174 then 0xf3f905b79142bfd2f1403ebff2dbcc4f548 else 0)))))) else (if j < 284 then (if j < 253 then (if j < 209 then (if j < 205 then (if j = 189 then 0x833ff44d01e40e7e1dee6811ddd950e90d8 else 0) else (if j = 205 then 0xee35920fe261502ee95a5bb942f56cffcd6 else 0)) else (if j < 218 then (if j = 209 then 0x853d1ffcbe5e153e0cf6df99e4fcd9f1108 else 0) else (if j = 218 then 0xe7f4f2cf806a8fcf555355fff28d99d5119 else 0))) else (if j < 272 then (if j < 254 then (if j = 253 then 0x7b3ff52cbde6141e4d8d52d38ea919e4529 else 0) else (if j = 254 then 0x81c2f41741919402cf8247bff4159638b65 else 0)) else (if j < 282 then (if j = 272 then 0xd6b584735c5ed23f012a47bff39d79c8562 else 0) else (if j = 282 then 0x7ffd0f28f56699fd78aacc54e5b4ccffd49 else 0)))) else (if j < 335 then (if j < 311 then (if j < 308 then (if j = 284 then 0xedb2432f3058bff4d17034b2c2cb5a959a0 else 0) else (if j = 308 then 0xd3f3e4b7c95c53cd351050b094d53fffd42 else 0)) else (if j < 314 then (if j = 311 then 0xe5f4464f733b7ff425052dfac38b85621ae else 0) else (if j = 314 then 0xf63712ffed610baffd163b3fe3558dfccc2 else 0))) else (if j < 355 then (if j < 352 then (if j = 335 then 0x813fff34fb68536e08dee31be410eede14c else 0) else (if j = 352 then 0xa8c013f76f65d253f3db42bb3225af68b69 else 0)) else (if j < 361 then (if j = 355 then 0x7d3d2fe0bb5459adccefded1b5f0f0ffcff else 0) else (if j < 380 then (if j = 361 then 0x654064db778f515113bd36fff5b143247e7 else 0) else (if j = 380 then 0xef6f35bb784f3ff2a138403f92b79e56d60 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 377 then (if j < 361 then (if j = 314 then 0x8000199600715bd6ae6e9f9946ba2b6ca63 else 0) else (if j = 361 then 0x800016ce1f41608ace6da2d716265a9b9b2 else 0)) else (if j < 380 then (if j = 377 then 0x8000157ed08c1ff70de079e137726f60e38 else 0) else (if j = 380 then 0x800016f65b7ddc39c5bd9d98f75e0280e20 else 0))) else (if j < 401 then (if j < 396 then (if j = 386 then 0x803f54cc01c22ea8d6a68225b3c75916af9 else 0) else (if j = 396 then 0x80001aa65091dc46596797a4457a5e63615 else 0)) else (if j < 404 then (if j = 401 then 0x803d4e5801a5a235e238f5a4a38dec42e08 else 0) else (if j = 404 then 0x803ff661058c0d7bc36cc3e561a6f192cf5 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 244 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 244 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 244 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 244 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 244 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 244 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 244 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 244 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 244 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 244 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 244 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 244 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 244 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 244 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 244 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 244 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 244 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 244 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 244 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 244 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 244 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 244 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 244 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 244 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 244 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 244 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 244. -/
theorem checked : Rows 244 245 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row244

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
