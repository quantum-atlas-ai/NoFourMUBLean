import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row268

private def orth (j : Nat) : Nat := (if j < 150 then (if j < 99 then (if j < 59 then (if j < 31 then (if j < 25 then (if j = 0 then 0x79fff3fb7f5795235bfe3b3a93894367fa7 else 0) else (if j = 25 then 0x9fc01db1484b5cce70b7d09686b09be3582 else 0)) else (if j < 35 then (if j = 31 then 0xe17c33bbfa44903fe9093ffee38124ffd11 else 0) else (if j = 35 then 0xea37e634f7ffcb3e7d2c4ad92e0514f6cd4 else 0))) else (if j < 78 then (if j < 75 then (if j = 59 then 0x85fff853503bb614dd16273945bf2b515f1 else 0) else (if j = 75 then 0x817ffa035c3af6433907443ed5077d235b9 else 0)) else (if j < 84 then (if j = 78 then 0xe57a9513ff41d0cfa0c21dbfa4a543fe92b else 0) else (if j = 84 then 0x7f3b759f1c26d9354bff362f5359a6a6b1d else 0)))) else (if j < 136 then (if j < 124 then (if j < 117 then (if j = 99 then 0xdb7625f76140d6bf14ef2dfff53535ce191 else 0) else (if j = 117 then 0x7f3ff8b36d3ff2047d294935161f8540d7c else 0)) else (if j < 128 then (if j = 124 then 0x703ff807785b78f1b51e53fc2397c43656d else 0) else (if j = 128 then 0x843d25c7593658037bff2ef5f4754d7e784 else 0))) else (if j < 147 then (if j < 144 then (if j = 136 then 0xd87705bbd24bd4fdccce36b4b54529ffd63 else 0) else (if j = 144 then 0xf234f66bd734974fa460163ff56ceaf259b else 0)) else (if j < 149 then (if j = 147 then 0x7afbe49b5e5e93633bff36fd23a57f5db76 else 0) else (if j = 149 then 0xf7f34750f1ffd42e007a38e2dde4ede0509 else 0))))) else (if j < 247 then (if j < 208 then (if j < 163 then (if j < 162 then (if j = 150 then 0x6cc01d1ce654243e58aadf0a25912ff457f else 0) else (if j = 162 then 0xe3786513b043d41f80dc413ff3b4f3ea974 else 0)) else (if j < 200 then (if j = 163 then 0x80c01ce0eb605b2dfd2bd914c50d2fe3152 else 0) else (if j = 200 then 0x6f3ff71f6c5a35c3812a4bb284c7bd56564 else 0))) else (if j < 230 then (if j < 229 then (if j = 208 then 0xe4f1b5e3cc3a9abdd0b3277356f105ffd6e else 0) else (if j = 229 then 0x777de40b564496d4abff4532f2b9819034f else 0)) else (if j < 245 then (if j = 230 then 0xee6a866ce7ffd18e24de45e1edb8f1db8fc else 0) else (if j = 245 then 0x78c01c59525262dd58cccb4d070123dc9ae else 0)))) else (if j < 302 then (if j < 287 then (if j < 251 then (if j = 247 then 0x7f7ff8138c45b962d51031fc8457934f98a else 0) else (if j = 251 then 0x7efff5af3d26da149ff53cef23d5429db6e else 0)) else (if j < 290 then (if j = 287 then 0x7e401e248b51606dcd2fe14af63d37fd112 else 0) else (if j = 290 then 0xecb0261cc7ffcd8e654246d86e00fafd4f0 else 0))) else (if j < 339 then (if j < 336 then (if j = 302 then 0x7a3ce3a7675c5493e3ff417a82918b7634b else 0) else (if j = 336 then 0x89401d85144aa30d7cd1cf4bc784f1f3567 else 0)) else (if j < 344 then (if j = 339 then 0x7d3bb4fb5e4f9363c7ff3436f3119e82357 else 0) else (if j < 390 then (if j = 344 then 0xe82de57517ffcf5df51c64df7c90f3ec0af else 0) else (if j = 390 then 0xf7b0b5fcafffd29e9d033d593f88d4e8922 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 327 then (if j = 312 then 0x80001516f5860f6b91d4445e2b6141822eb else 0) else (if j = 327 then 0x803ffc5a356def10ade3289b5b75fdbedd4 else 0)) else (if j < 401 then (if j = 365 then 0x803ff736690a30d48b74321cfc519ab4de7 else 0) else (if j = 401 then 0x803bd8dc01c0ea04a6fd35e48b94cd9c2c0 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 268 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 268 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 268 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 268 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 268 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 268 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 268 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 268 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 268 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 268 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 268 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 268 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 268 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 268 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 268 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 268 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 268 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 268 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 268 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 268 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 268 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 268 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 268 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 268 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 268 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 268 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 268. -/
theorem checked : Rows 268 269 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row268

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
