import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row173

private def orth (j : Nat) : Nat := (if j < 205 then (if j < 120 then (if j < 79 then (if j < 23 then (if j < 18 then (if j = 11 then 0xeaf59fc928e450b3c959e10f1ffd6748106 else 0) else (if j = 18 then 0x97c3cea18946d04f40e0ffc745e183dd51d else 0)) else (if j < 24 then (if j = 23 then 0x76413ffd5a51b5237133e20e64d3dc5b514 else 0) else (if j = 24 then 0x92c01f599545918f18a1fcc6e57557e814a else 0))) else (if j < 86 then (if j < 85 then (if j = 79 then 0x1a70f1ddb97376443b91565104b3ff3cb79 else 0) else (if j = 85 then 0xfa349ffcc1df52d35dbff713df010e574bc else 0)) else (if j < 103 then (if j = 86 then 0x7882dffd2c5634e47d10d5d244b7f94e526 else 0) else (if j = 103 then 0x5ac0114b8861b8b5b9a752bc42bbdc604e7 else 0)))) else (if j < 159 then (if j < 135 then (if j < 131 then (if j = 120 then 0x94c0affd2e4d78a40d11f6505537c04fcd5 else 0) else (if j = 131 then 0xfefa2c19093f58303593a9264f3ff48395 else 0)) else (if j < 139 then (if j = 135 then 0xe4b79ffd38fa11c358efd84b7ff5fd500ae else 0) else (if j = 139 then 0xa3de1a1a062bcb32bd9608ae3efe73bbff else 0))) else (if j < 181 then (if j < 174 then (if j = 159 then 0x8f801f4136500b7fb118fdccf43589f30d8 else 0) else (if j = 174 then 0x8c007ffd6e48340510f0df4fd60bce44d24 else 0)) else (if j < 189 then (if j = 181 then 0x7e801403515f3414bdc38474d3f32e52130 else 0) else (if j < 194 then (if j = 189 then 0x1977b1ed8f56ba93d3ff76516323ac37fbf else 0) else (if j = 194 then 0x5e0013bb463478d77d8f5274f4f7c849140 else 0)))))) else (if j < 272 then (if j < 248 then (if j < 218 then (if j < 215 then (if j = 205 then 0x7f001f052e4b90af011adfcbb4cdb0f3517 else 0) else (if j = 215 then 0xf0f29fa113f350336d5affccfec1765a4a4 else 0)) else (if j < 221 then (if j = 218 then 0x74c01ee4ed50155f70e9e50275de09d9d5d else 0) else (if j = 221 then 0x55c061dfc84d39a6156e5739c2bbff45148 else 0))) else (if j < 253 then (if j < 252 then (if j = 248 then 0xd97bfffd08fd97a3f88acf504e4a9255445 else 0) else (if j = 252 then 0x31b4623e2b60801f1ffb6e0d23cd4cea78e else 0)) else (if j < 256 then (if j = 253 then 0x1235a2c5786579c2c7f569978207ff3ef66 else 0) else (if j = 256 then 0x72401293a35a38155d796ebbe2eb6e4c92e else 0)))) else (if j < 308 then (if j < 284 then (if j < 278 then (if j = 272 then 0x8541af1d5741153f74aef40016c9bed3172 else 0) else (if j = 278 then 0xe9ba8ffcedf25563ad09e492de3dd55d069 else 0)) else (if j < 307 then (if j = 284 then 0x89c01f75125eb833c524f3530457935ece0 else 0) else (if j = 307 then 0xe7362ffd04fd56120d23e24ebe8a0769c3c else 0))) else (if j < 314 then (if j < 311 then (if j = 308 then 0x99002fbdaa438b5f98befa8f741915ffd05 else 0) else (if j = 311 then 0x89401ff5694678e4e0bbf5cb65b7b548131 else 0)) else (if j < 369 then (if j = 314 then 0x7cc01f8d413d11efd0d7f04275b1e8e951f else 0) else (if j < 380 then (if j = 369 then 0x18b291058d72f8f4b3ab4a0c35f7bd373ff else 0) else (if j = 380 then 0x6b42fffd704c7234d508cb0e1577ee4cd75 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 297 then (if j = 120 then 0x80001805bf771bc92e5e849997f19a9ca4d else 0) else (if j < 379 then (if j = 297 then 0x803ff6c25790a0a6c1fd99a766a61182561 else 0) else (if j = 379 then 0x80001b0ae70f25da99187f2198f60e6ede5 else 0))) else (if j < 403 then (if j < 396 then (if j = 386 then 0x8000176502b41c4a79f283d818f1949d62b else 0) else (if j = 396 then 0x80001b523aa4d0d9090fa09ef8d157991a1 else 0)) else (if j < 407 then (if j = 403 then 0x803f55afff9ddc90ee1cbbd1362dc3bc1be else 0) else (if j = 407 then 0x8000196e91a358baac518521896d8591dad else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 173 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 173 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 173 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 173 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 173 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 173 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 173 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 173 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 173 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 173 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 173 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 173 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 173 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 173 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 173 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 173 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 173 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 173 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 173 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 173 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 173 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 173 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 173 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 173 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 173 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 173 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 173. -/
theorem checked : Rows 173 174 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row173

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
