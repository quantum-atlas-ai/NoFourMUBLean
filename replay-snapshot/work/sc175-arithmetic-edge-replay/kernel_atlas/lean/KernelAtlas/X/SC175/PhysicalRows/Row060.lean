import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row060

private def orth (j : Nat) : Nat := (if j < 143 then (if j < 44 then (if j < 28 then (if j < 19 then (if j < 10 then (if j = 3 then 0x7c0013b917e7d6747bd753522f44e14d3ab else 0) else (if j = 10 then 0x8c0013e1cadf917de5306dcc8d851dda599 else 0)) else (if j < 20 then (if j = 19 then 0xd6b93ff33f005d49848edd77d538e733a0b else 0) else (if j = 20 then 0x18ba1490f2577c9317ff1f16b7df7d4fb66 else 0))) else (if j < 37 then (if j < 34 then (if j = 28 then 0x6400140516e950657be04c504ec5413f7dc else 0) else (if j = 34 then 0x7bc0160d02d05b5ddd0f5793cc28badbe33 else 0)) else (if j < 39 then (if j = 37 then 0x7e0015155ee3947dfd0959ce4d78edd9e03 else 0) else (if j = 39 then 0x277ba2bcfe5a3ee3ffff1816ca3b433bb75 else 0)))) else (if j < 73 then (if j < 52 then (if j < 50 then (if j = 44 then 0xdf31dd8b8e3ba5c71001e431e6711134dd1 else 0) else (if j = 50 then 0x5680a28b9638d3a7d7b64fbba3b95431bff else 0)) else (if j < 61 then (if j = 52 then 0x8000134511eb92f59bda5992feb911347da else 0) else (if j = 61 then 0xde366ffd05e21375c8cbdd8e8e98765662d else 0))) else (if j < 108 then (if j < 101 then (if j = 73 then 0x7e4012f7964a96056fc75f37d6f93d1ff8e else 0) else (if j = 101 then 0x16b734651b3a7cb467ff3a5086c7ec34ba2 else 0)) else (if j < 121 then (if j = 108 then 0xec307eb91de29d95c860ffcdbf01692fd3e else 0) else (if j < 140 then (if j = 121 then 0x91401521d4e4941d24c94d53cea4f1eb149 else 0) else (if j = 140 then 0x1f7a24095b4837c423ff428d075bb44a773 else 0)))))) else (if j < 246 then (if j < 227 then (if j < 207 then (if j < 146 then (if j = 143 then 0xf5796ffceaea5855a080fd0befc8c341594 else 0) else (if j = 146 then 0xe5af1f30f8d75bb580c4d80e5ffca262990 else 0)) else (if j < 219 then (if j = 207 then 0x78c0b33d56e252253fe15d4caffd2e48b71 else 0) else (if j = 219 then 0xeceafeecf1dcdf659885ea4e9ffcfe4a149 else 0))) else (if j < 241 then (if j < 232 then (if j = 227 then 0xe7855353b40b9d387f93512e5879d403ff else 0) else (if j = 232 then 0x630013738c2c1646e7cb4c3e545cdd4afcd else 0)) else (if j < 242 then (if j = 241 then 0xef724ffd17e79a05345ffc8acf70e946185 else 0) else (if j < 244 then (if j = 242 then 0x2a7f11a94e463e0547ff364d4a1fe030b2a else 0) else (if j = 244 then 0x7340138bad39187503c74c7767450c25fe4 else 0))))) else (if j < 300 then (if j < 285 then (if j < 262 then (if j = 246 then 0xedae0e1cacdbe03608d9dad28ffcc854157 else 0) else (if j = 262 then 0x684042c3a44856a5b3b657b3b6618213bff else 0)) else (if j < 293 then (if j = 285 then 0xa3001419c8e1550e78bf650fdf54a8ea14a else 0) else (if j = 293 then 0x5885b383853816b733844cb5c5196432bff else 0))) else (if j < 356 then (if j < 320 then (if j = 300 then 0x8c4014f9b7d859dce4d54e989ce8d7f6952 else 0) else (if j = 320 then 0xb001153e36d7d22c64e164933ffcf3d80e9 else 0)) else (if j < 365 then (if j = 356 then 0x850012dd5dded275d7d5688edf254438b82 else 0) else (if j < 376 then (if j = 365 then 0x700013b927f356347f9c4c159d5cf64bbfb else 0) else (if j = 376 then 0x86c0142d81eb963e74c64c121ddcb1fbd98 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 356 then (if j < 255 then (if j = 3 then 0x80001955f177a4f7ada29fe4163df36c20f else 0) else (if j < 348 then (if j = 255 then 0x8000141e544c2e89024c732276266d7e21f else 0) else (if j = 348 then 0x803ff8c1cc616ef89d6973d7d61a9d64aff else 0))) else (if j < 392 then (if j = 356 then 0x8000174e7573df6a954e96254635e477a05 else 0) else (if j < 394 then (if j = 392 then 0x803ffb62072da2f32b735cd7ab0197b21f5 else 0) else (if j = 394 then 0x803ff6def34f23e85dc5c81c799d893f62e else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 60 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 60 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 60 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 60 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 60 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 60 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 60 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 60 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 60 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 60 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 60 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 60 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 60 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 60 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 60 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 60 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 60 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 60 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 60 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 60 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 60 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 60 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 60 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 60 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 60 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 60 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 60. -/
theorem checked : Rows 60 61 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row060

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
