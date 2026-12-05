import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row173
private def orth (j : Nat) : Nat := (if j < 253 then (if j < 215 then (if j < 189 then (if j < 181 then (if j = 174 then 0x8c007ffd6e48340510f0df4fd60bce44d24 else 0) else (if j = 181 then 0x7e801403515f3414bdc38474d3f32e52130 else 0)) else (if j < 194 then (if j = 189 then 0x1977b1ed8f56ba93d3ff76516323ac37fbf else 0) else (if j < 205 then (if j = 194 then 0x5e0013bb463478d77d8f5274f4f7c849140 else 0) else (if j = 205 then 0x7f001f052e4b90af011adfcbb4cdb0f3517 else 0)))) else (if j < 221 then (if j < 218 then (if j = 215 then 0xf0f29fa113f350336d5affccfec1765a4a4 else 0) else (if j = 218 then 0x74c01ee4ed50155f70e9e50275de09d9d5d else 0)) else (if j < 248 then (if j = 221 then 0x55c061dfc84d39a6156e5739c2bbff45148 else 0) else (if j < 252 then (if j = 248 then 0xd97bfffd08fd97a3f88acf504e4a9255445 else 0) else (if j = 252 then 0x31b4623e2b60801f1ffb6e0d23cd4cea78e else 0))))) else (if j < 307 then (if j < 272 then (if j < 256 then (if j = 253 then 0x1235a2c5786579c2c7f569978207ff3ef66 else 0) else (if j = 256 then 0x72401293a35a38155d796ebbe2eb6e4c92e else 0)) else (if j < 278 then (if j = 272 then 0x8541af1d5741153f74aef40016c9bed3172 else 0) else (if j < 284 then (if j = 278 then 0xe9ba8ffcedf25563ad09e492de3dd55d069 else 0) else (if j = 284 then 0x89c01f75125eb833c524f3530457935ece0 else 0)))) else (if j < 314 then (if j < 308 then (if j = 307 then 0xe7362ffd04fd56120d23e24ebe8a0769c3c else 0) else (if j < 311 then (if j = 308 then 0x99002fbdaa438b5f98befa8f741915ffd05 else 0) else (if j = 311 then 0x89401ff5694678e4e0bbf5cb65b7b548131 else 0))) else (if j < 369 then (if j = 314 then 0x7cc01f8d413d11efd0d7f04275b1e8e951f else 0) else (if j < 380 then (if j = 369 then 0x18b291058d72f8f4b3ab4a0c35f7bd373ff else 0) else (if j = 380 then 0x6b42fffd704c7234d508cb0e1577ee4cd75 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 396 then (if j < 379 then (if j = 297 then 0x803ff6c25790a0a6c1fd99a766a61182561 else 0) else (if j < 386 then (if j = 379 then 0x80001b0ae70f25da99187f2198f60e6ede5 else 0) else (if j = 386 then 0x8000176502b41c4a79f283d818f1949d62b else 0))) else (if j < 403 then (if j = 396 then 0x80001b523aa4d0d9090fa09ef8d157991a1 else 0) else (if j < 407 then (if j = 403 then 0x803f55afff9ddc90ee1cbbd1362dc3bc1be else 0) else (if j = 407 then 0x8000196e91a358baac518521896d8591dad else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 173 orth unbiased (173 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 11 (fun d => checkPair 173 orth unbiased (173 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 173 pass both released edge tests. -/
theorem checked : Rows 173 174 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row173

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
