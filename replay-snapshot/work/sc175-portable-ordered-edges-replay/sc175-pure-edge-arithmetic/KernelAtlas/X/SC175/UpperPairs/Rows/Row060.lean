import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row060
private def orth (j : Nat) : Nat := (if j < 241 then (if j < 143 then (if j < 108 then (if j < 73 then (if j = 61 then 0xde366ffd05e21375c8cbdd8e8e98765662d else 0) else (if j < 101 then (if j = 73 then 0x7e4012f7964a96056fc75f37d6f93d1ff8e else 0) else (if j = 101 then 0x16b734651b3a7cb467ff3a5086c7ec34ba2 else 0))) else (if j < 121 then (if j = 108 then 0xec307eb91de29d95c860ffcdbf01692fd3e else 0) else (if j < 140 then (if j = 121 then 0x91401521d4e4941d24c94d53cea4f1eb149 else 0) else (if j = 140 then 0x1f7a24095b4837c423ff428d075bb44a773 else 0)))) else (if j < 219 then (if j < 146 then (if j = 143 then 0xf5796ffceaea5855a080fd0befc8c341594 else 0) else (if j < 207 then (if j = 146 then 0xe5af1f30f8d75bb580c4d80e5ffca262990 else 0) else (if j = 207 then 0x78c0b33d56e252253fe15d4caffd2e48b71 else 0))) else (if j < 227 then (if j = 219 then 0xeceafeecf1dcdf659885ea4e9ffcfe4a149 else 0) else (if j < 232 then (if j = 227 then 0xe7855353b40b9d387f93512e5879d403ff else 0) else (if j = 232 then 0x630013738c2c1646e7cb4c3e545cdd4afcd else 0))))) else (if j < 293 then (if j < 246 then (if j < 242 then (if j = 241 then 0xef724ffd17e79a05345ffc8acf70e946185 else 0) else (if j < 244 then (if j = 242 then 0x2a7f11a94e463e0547ff364d4a1fe030b2a else 0) else (if j = 244 then 0x7340138bad39187503c74c7767450c25fe4 else 0))) else (if j < 262 then (if j = 246 then 0xedae0e1cacdbe03608d9dad28ffcc854157 else 0) else (if j < 285 then (if j = 262 then 0x684042c3a44856a5b3b657b3b6618213bff else 0) else (if j = 285 then 0xa3001419c8e1550e78bf650fdf54a8ea14a else 0)))) else (if j < 356 then (if j < 300 then (if j = 293 then 0x5885b383853816b733844cb5c5196432bff else 0) else (if j < 320 then (if j = 300 then 0x8c4014f9b7d859dce4d54e989ce8d7f6952 else 0) else (if j = 320 then 0xb001153e36d7d22c64e164933ffcf3d80e9 else 0))) else (if j < 365 then (if j = 356 then 0x850012dd5dded275d7d5688edf254438b82 else 0) else (if j < 376 then (if j = 365 then 0x700013b927f356347f9c4c159d5cf64bbfb else 0) else (if j = 376 then 0x86c0142d81eb963e74c64c121ddcb1fbd98 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 356 then (if j < 348 then (if j = 255 then 0x8000141e544c2e89024c732276266d7e21f else 0) else (if j = 348 then 0x803ff8c1cc616ef89d6973d7d61a9d64aff else 0)) else (if j < 392 then (if j = 356 then 0x8000174e7573df6a954e96254635e477a05 else 0) else (if j < 394 then (if j = 392 then 0x803ffb62072da2f32b735cd7ab0197b21f5 else 0) else (if j = 394 then 0x803ff6def34f23e85dc5c81c799d893f62e else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 60 orth unbiased (60 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 12 (fun d => checkPair 60 orth unbiased (60 + (336 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 60 pass both released edge tests. -/
theorem checked : Rows 60 61 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window160
  · exact window176
  · exact window192
  · exact window208
  · exact window224
  · exact window240
  · exact window256
  · exact window272
  · exact window288
  · exact window304
  · exact window320
  · exact window336
end Row060

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
