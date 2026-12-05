import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row353

private def orth (j : Nat) : Nat := (if j < 208 then (if j < 75 then (if j < 59 then (if j < 14 then (if j = 2 then 0x173911f3c32b3a981d6544be842bff464e4 else 0) else (if j = 14 then 0x7f3ffe48faf3cb457595f650ce9d604d8de else 0)) else (if j < 67 then (if j = 59 then 0x2db66d6d0944be757147ffd225832e4992b else 0) else (if j = 67 then 0x16342313ff34b8c63552657ae3bfcb26d69 else 0))) else (if j < 124 then (if j < 117 then (if j = 75 then 0x2dbc4ff9022f7b85dd14e9cf64f3ff32161 else 0) else (if j = 117 then 0x1c395ffcd93efcf4a536f79514bff239cc9 else 0)) else (if j < 136 then (if j = 124 then 0x2576afd0de47b6559547d394c403ff45950 else 0) else (if j < 200 then (if j = 136 then 0x76bffe9943528fee094ce011c4999bea8f9 else 0) else (if j = 200 then 0x14b42ffcb14fb9f4a14be6d7c3c7f5480e3 else 0))))) else (if j < 247 then (if j < 235 then (if j < 210 then (if j = 208 then 0x81fffe7593448ccecd40ef9105ad27f00e0 else 0) else (if j = 210 then 0x7fc01281206bf8557bae5095e4a79b307db else 0)) else (if j < 237 then (if j = 235 then 0x71fffdec9fed0df54a01fd54de05215acb1 else 0) else (if j = 237 then 0x1f30d267d33cb4c7298b593663dbff38d5e else 0))) else (if j < 266 then (if j < 258 then (if j = 247 then 0x21badffcf430bcc4c14ff3ce642ffe47126 else 0) else (if j = 258 then 0x19b4ee24db4dff24c941ffd4c47b62500f6 else 0)) else (if j < 384 then (if j = 266 then 0x8b15163ff40ba862d755f3e5337f43c0ee else 0) else (if j < 398 then (if j = 384 then 0x73fe5e0cd1ee0a0579f6ffd33e6d174bced else 0) else (if j = 398 then 0x8691893a0453df2ffc6d8e5e23a98de39e0 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 230 then (if j < 144 then (if j < 58 then (if j < 31 then (if j = 2 then 0x80001a75e6719d66ee279cdfda11706f9df else 0) else (if j < 35 then (if j = 31 then 0x800014ce849c9b965e877d6aca3da1511eb else 0) else (if j = 35 then 0x80001902718115a8c1c1962949657086d2f else 0))) else (if j < 78 then (if j < 67 then (if j = 58 then 0x800015ee645164c8aa6570a81795e17ce04 else 0) else (if j = 67 then 0x800018a9879659e952048f1fc9ad6e8a9c5 else 0)) else (if j < 136 then (if j = 78 then 0x80001662959098e606847d2c89dd9359dd3 else 0) else (if j = 136 then 0x800016aa0d9260373a307aa849cdcb5c9e1 else 0)))) else (if j < 162 then (if j < 149 then (if j = 144 then 0x80001746587f24d60e0b736b2935e9621c3 else 0) else (if j < 160 then (if j = 149 then 0x80001a662e7edc07e5859f67d9715383949 else 0) else (if j = 160 then 0x80001991a98f97e76a5c961f2a2168769ec else 0))) else (if j < 204 then (if j < 169 then (if j = 162 then 0x8000159664936315f63c6f27d94df35e208 else 0) else (if j = 169 then 0x800016261f78674969aa6fe967721782dac else 0)) else (if j < 210 then (if j = 204 then 0x800016aa89579ec8c252776797a9b27fe0f else 0) else (if j = 210 then 0x80001925f876de3831f593e6c981888115a else 0))))) else (if j < 382 then (if j < 290 then (if j < 235 then (if j = 230 then 0x800018f9e7999b0945738ba6da55847ed51 else 0) else (if j < 250 then (if j = 235 then 0x800017fdf56929c751f8706728361672ddf else 0) else (if j = 250 then 0x80001a5584839c8869f79a5e099164829e4 else 0))) else (if j < 356 then (if j < 316 then (if j = 290 then 0x800017de579b957a016d85e86a398d8293e else 0) else (if j = 316 then 0x800019ea748b6265117c70a4084a077c5f4 else 0)) else (if j < 376 then (if j = 356 then 0x803ffa0dfea7d56919448a9f36e6895da2c else 0) else (if j = 376 then 0x803ff532368470298d08b3d97791998f1e0 else 0)))) else (if j < 399 then (if j < 386 then (if j = 382 then 0x800019158b69abd73dfd8c1a074df687a49 else 0) else (if j < 390 then (if j = 386 then 0x803f64913fffdd07e9d46020ef89d9429ac else 0) else (if j = 390 then 0x800018963ba817e929398224c9e59b86d7c else 0))) else (if j < 402 then (if j < 400 then (if j = 399 then 0x803ff62ee862697605ecb619c8458f9d577 else 0) else (if j = 400 then 0x803e93f5b0a03ff71d0e5febb43f947d12f else 0)) else (if j < 406 then (if j = 402 then 0x803ffdf5cc6cc9a78a88f6e2f66103ae0a2 else 0) else (if j = 406 then 0x80001b126ba542287dfbbb27e8ecdf59219 else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 353 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 353 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 353 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 353 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 353 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 353 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 353 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 353 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 353 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 353 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 353 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 353 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 353 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 353 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 353 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 353 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 353 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 353 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 353 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 353 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 353 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 353 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 353 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 353 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 353 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 353 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 353. -/
theorem checked : Rows 353 354 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row353

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
