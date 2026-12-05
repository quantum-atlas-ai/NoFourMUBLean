import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row181

private def orth (j : Nat) : Nat := (if j < 140 then (if j < 39 then (if j < 20 then (if j < 10 then (if j < 8 then (if j = 3 then 0xf0ef945f743f19c37bff39b753792988b7c else 0) else (if j = 8 then 0x7d3e64f91fffd21e0503659f0d64d9e38ba else 0)) else (if j < 15 then (if j = 10 then 0xd8b3251f684654ff591443bff4b11cd1565 else 0) else (if j = 15 then 0x7e0017b76857b8a22d374b7c937f9b41d89 else 0))) else (if j < 34 then (if j < 28 then (if j = 20 then 0x7ebffd90c84c5fdeb4f9f54f34b931e0d57 else 0) else (if j = 28 then 0xed6c05235f4c9712dfff2c3a14155f6df94 else 0)) else (if j < 37 then (if j = 34 then 0xf4f4865b9f20d90ffcba327f85ec68e79bf else 0) else (if j = 37 then 0xeef3d62ba33f541fb0aa37fff48cc4e61a3 else 0)))) else (if j < 101 then (if j < 87 then (if j < 52 then (if j = 39 then 0x7dbffea46c4adf0e8130ef4cf56d27fe0fa else 0) else (if j = 52 then 0xf53593f7945e56225ffe31bcf440fe57bff else 0)) else (if j < 89 then (if j = 87 then 0x7300178f8d4a33a3455e4bf804fb9552d33 else 0) else (if j = 89 then 0x81bff570e0f8d22ec50f429b1f28ebdf113 else 0))) else (if j < 121 then (if j < 106 then (if j = 101 then 0x873ffded1f475d6e3ce4db1586a49be655f else 0) else (if j = 106 then 0x84fd6504cbffd0fe9142509aae50e2edce7 else 0)) else (if j < 138 then (if j = 121 then 0xe9f61567db49128ef4c337ba04f10bffd3c else 0) else (if j = 138 then 0x62c0191f6c4873827158573f74837c2956c else 0))))) else (if j < 300 then (if j < 207 then (if j < 173 then (if j < 153 then (if j = 140 then 0x897ffcb1374ee27da4d3d54e36a502e3192 else 0) else (if j = 153 then 0x80fff6013ffecefe48c553a6ecf522d1c9e else 0)) else (if j < 198 then (if j = 173 then 0x818018474d3f32e52130403515f3414bdc3 else 0) else (if j = 198 then 0x897ff68d21ff96cdfc524667fdf0d3c6cfe else 0))) else (if j < 242 then (if j < 227 then (if j = 207 then 0xe66e73bb6d525633e7ff3c3a52ad877eb3f else 0) else (if j = 227 then 0x88bffcfd0959daee0921da1595690be0d57 else 0)) else (if j < 285 then (if j = 242 then 0x8dbffdd50d42e50e08a1d9cc7714bbf8d6f else 0) else (if j = 285 then 0xe2b96467b440540ffcf449ff2424c6f254e else 0)))) else (if j < 347 then (if j < 334 then (if j < 320 then (if j = 300 then 0xe9350537ca2e184f20e533796664d3ffd31 else 0) else (if j = 320 then 0xddbcb413af49127ff9043e3ff46d35ec508 else 0)) else (if j < 343 then (if j = 334 then 0x823ff52cddfb522e49365515ce5cd4fa8fa else 0) else (if j = 343 then 0x89401877653c7563f53939bcc4fb3e459bc else 0))) else (if j < 362 then (if j < 356 then (if j = 347 then 0x7e3ff5ad1bf1906dd9385a5abd7916e64df else 0) else (if j = 356 then 0xe2b473b75d65d92327c33c7ff3d1495a36a else 0)) else (if j < 376 then (if j = 362 then 0x594228af914ff8f155215dbb6403ff26d39 else 0) else (if j < 399 then (if j = 376 then 0xea33454fe04195deccb646b924ccbcffd66 else 0) else (if j = 399 then 0xe735e57b8c38952fa8f9317ff58114e0d45 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j = 378 then 0x80001a2e636722b52203831e2779ef70e82 else 0) else (if j < 393 then (if j = 391 then 0x8000194ecf096b88d1cd8ea3b64d6c89668 else 0) else (if j = 393 then 0x803ffd6902883325f8d478ecf6c0b7846d6 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 181 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 181 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 181 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 181 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 181 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 181 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 181 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 181 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 181 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 181 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 181 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 181 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 181 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 181 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 181 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 181 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 181 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 181 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 181 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 181 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 181 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 181 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 181 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 181 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 181 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 181 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 181. -/
theorem checked : Rows 181 182 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row181

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
