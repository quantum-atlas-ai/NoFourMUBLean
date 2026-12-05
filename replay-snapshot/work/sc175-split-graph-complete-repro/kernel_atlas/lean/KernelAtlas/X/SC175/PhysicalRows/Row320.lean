import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row320

private def orth (j : Nat) : Nat := (if j < 183 then (if j < 120 then (if j < 85 then (if j < 30 then (if j < 23 then (if j = 11 then 0x837e7377574bd714b7ff517692ad7e75b53 else 0) else (if j = 23 then 0x2a3ffe7ccd4aa2edb4d0eec9165114f2543 else 0)) else (if j < 60 then (if j = 30 then 0x65c21608bcffd51d551d53580e30c8ebd30 else 0) else (if j = 60 then 0x5001164933ffcf3d80e953e36d7d22c64e1 else 0))) else (if j < 96 then (if j < 86 then (if j = 85 then 0x853fc4a3552c9a54b3ff4cb2d389308a767 else 0) else (if j = 86 then 0x1abffff4df409e6f2073edd166845dfe93b else 0)) else (if j < 103 then (if j = 96 then 0x428805f127ffd24d1cf365a29c60ead7ce0 else 0) else (if j = 103 then 0x3c3c055f6744179ee8ff3dbff5311cc8980 else 0)))) else (if j < 135 then (if j < 126 then (if j < 125 then (if j = 120 then 0x153a3fdc5345209e84f8ffcb15a4fcff0ef else 0) else (if j = 125 then 0x4346e6714affd4ccc09f60299ce4edb48ef else 0)) else (if j < 130 then (if j = 126 then 0x8e3ff82f4e46f8b3b514403de4cb58301d8 else 0) else (if j = 130 then 0x877ff6c38d4b3933b5173bf6a4c7ae5696e else 0))) else (if j < 174 then (if j < 152 then (if j = 135 then 0x877b639f615c53145fff49f8729da16df52 else 0) else (if j = 152 then 0x3c774547c54d578d18f74630a5d929ffd41 else 0)) else (if j < 181 then (if j = 174 then 0x31b73df4c75b61dcdcfccbcd96e50dffd34 else 0) else (if j = 181 then 0x22bcb3e3ff46d35ec508413af49127ff904 else 0))))) else (if j < 256 then (if j < 221 then (if j < 215 then (if j < 194 then (if j = 183 then 0x803ff80f70537882312c593eb4539f20d79 else 0) else (if j = 194 then 0x3a7ff52bdb28dc8efcb120fbb708def6149 else 0)) else (if j < 217 then (if j = 215 then 0x86bb24ff302e99151bff433393198f9331a else 0) else (if j = 217 then 0x96bff8bb7735b6d460ff3f7865ff9831d9e else 0))) else (if j < 248 then (if j < 240 then (if j = 221 then 0x38bff563cb36582f5caa39bfa4e4a9ea995 else 0) else (if j = 240 then 0x8e3ff617694879a509152875d4ff546b9c1 else 0)) else (if j < 254 then (if j = 248 then 0x8bbc642b635c54537bff427bd3e56e51f8c else 0) else (if j = 254 then 0x618015d0f0f80f1d2d7f5e54ada904f3501 else 0)))) else (if j < 311 then (if j < 284 then (if j < 278 then (if j = 256 then 0x29fb4487cf45d3cf54e845bff3ccf5ec153 else 0) else (if j = 278 then 0x877f443f7c4757f367ff44ba243d14627a0 else 0)) else (if j < 307 then (if j = 284 then 0x127d8efc49579d9eed06fecd13f139ffd00 else 0) else (if j = 307 then 0x8dba9483644bd673a3ff4276f3a96076b64 else 0))) else (if j < 341 then (if j < 313 then (if j = 311 then 0x2fba8e44aa4de73d88b9e605864133ffd4e else 0) else (if j = 313 then 0x997ff857742e782510f92539f6374347ddd else 0)) else (if j < 349 then (if j = 341 then 0x437b5597d23f5a9db4b73c747608e2ffd65 else 0) else (if j < 352 then (if j = 349 then 0x303e1533e13d946f44c5293ff5052af2d27 else 0) else (if j = 352 then 0x68c016b4e0f895ed60db445f1e18e9d7532 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 404 then (if j = 391 then 0x800017828d313189416862a289aa2c771dc else 0) else (if j = 404 then 0x800017119e86d03bbe928a97a8e1a09622b else 0))

private theorem window0 : allNat 16 (fun d => checkPair 320 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 320 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 320 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 320 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 320 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 320 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 320 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 320 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 320 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 320 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 320 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 320 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 320 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 320 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 320 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 320 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 320 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 320 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 320 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 320 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 320 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 320 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 320 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 320 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 320 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 320 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 320. -/
theorem checked : Rows 320 321 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row320

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
