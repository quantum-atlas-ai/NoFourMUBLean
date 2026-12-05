import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row203

private def orth (j : Nat) : Nat := (if j < 191 then (if j < 99 then (if j < 59 then (if j < 35 then (if j < 31 then (if j = 16 then 0x5c8115a1bce689ff4ccf4a8baffd33e8948 else 0) else (if j = 31 then 0x948013939743d2170f9147f755157f3abbf else 0)) else (if j < 43 then (if j = 35 then 0x8480154960f08ee43393448efe296f4f7c9 else 0) else (if j = 43 then 0x73c145d134e78dfffcdc4a47ef091ede601 else 0))) else (if j < 78 then (if j < 77 then (if j = 59 then 0x1e773e3980edd6a4bca1ffcc7e5d644452f else 0) else (if j = 77 then 0xedad18615f3df912f3452bdb94334f4ffff else 0)) else (if j < 97 then (if j = 78 then 0x8c8014fbd1404fb5839630ba6679893ab87 else 0) else (if j = 97 then 0xf234769d6a16fd8457a74d8dd4fbff39bcb else 0)))) else (if j < 149 then (if j < 124 then (if j < 109 then (if j = 99 then 0x8900163b9f2f56649b8a2bfb96291c57794 else 0) else (if j = 109 then 0x710194b95ee70bdffd1c65835ea542db5de else 0)) else (if j < 144 then (if j = 124 then 0x11bd3fd4d2ffd2937933da8fef2c5163ded else 0) else (if j = 144 then 0x6980166ba24895936b6f30bb88d93a4dadf else 0))) else (if j < 177 then (if j < 155 then (if j = 149 then 0x77c0162132e5539357a235542ec52564b81 else 0) else (if j = 155 then 0xf5eef7496024fd232f9e32529527b743fff else 0)) else (if j < 190 then (if j = 177 then 0xfe2e38f55433b911e3983cd36327c2537ff else 0) else (if j = 190 then 0x6a4015f151e04f7f54e64b4cae8522e6dac else 0))))) else (if j < 289 then (if j < 247 then (if j < 210 then (if j < 200 then (if j = 191 then 0xeab6755146447ff297b005d887b776563a6 else 0) else (if j = 200 then 0x763e9c93f8ded3691ce3d49fe89665504 else 0)) else (if j < 230 then (if j = 210 then 0x724115e10af412d3ab9738d61d91214dfff else 0) else (if j = 230 then 0x59c095fcf4ed10a3ffd13ad47ffd0052f84 else 0))) else (if j < 279 then (if j < 258 then (if j = 247 then 0x187c1ffd37f71302fd00f849fe7cad61dad else 0) else (if j = 258 then 0xf736e311eee9c6464bef3cf1ffd254f8de else 0)) else (if j < 281 then (if j = 279 then 0xea6789218a2fb593633e4f14a35f6b4e7ff else 0) else (if j = 281 then 0xddb1376a0f197e2f4001310c769798e9592 else 0)))) else (if j < 337 then (if j < 299 then (if j < 290 then (if j = 289 then 0x524455b9cbe38d9f6c843d121ffd0ef1917 else 0) else (if j = 290 then 0x6500152959ea0bc4fbbb4e4fbf89544737b else 0)) else (if j < 325 then (if j = 299 then 0x6580157d6dec112fc08239521e98e7fc57c else 0) else (if j = 325 then 0x5705055da0dd8e1f98cc5aca7ffd0bdbd75 else 0))) else (if j < 358 then (if j < 344 then (if j = 337 then 0xf56c284d5010bbd46f8362cfb2bfff373f0 else 0) else (if j = 344 then 0x6800143951f310a4f78e5212ade5363ffe1 else 0)) else (if j < 390 then (if j = 358 then 0xe977f4e9762e3ff3c3a92192f7bf8f3b7df else 0) else (if j = 390 then 0x678215294fe11323bbc348d04ffd195cf4d else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 348 then (if j < 258 then (if j < 149 then (if j = 35 then 0x8000187e8a609c18d5df6c60c7264ba559b else 0) else (if j < 162 then (if j = 149 then 0x80001a36397063a76d64721f36e2679f9a8 else 0) else (if j = 162 then 0x80001775cb9be647e58c8098f8c64698197 else 0))) else (if j < 325 then (if j = 258 then 0x80001825cf8998182e775b23265e2897e45 else 0) else (if j < 344 then (if j = 325 then 0x80001691fd8ca336da446ce266b25589202 else 0) else (if j = 344 then 0x800015d23651a60a9e096b9f471262a8597 else 0)))) else (if j < 391 then (if j < 358 then (if j = 348 then 0x800015c65738eeb986095ea0f7668992dcb else 0) else (if j < 371 then (if j = 358 then 0x800018867d6bd6bae98e846207ddc99c59e else 0) else (if j = 371 then 0x800017da817ce173ae9675a586223c7e616 else 0))) else (if j < 398 then (if j = 391 then 0x803ff8ad6a9535e4b98c42279da0d7be148 else 0) else (if j < 404 then (if j = 398 then 0x803ffb8a0c90dacbe42a5d1247c30f75694 else 0) else (if j = 404 then 0x803916fe19564ddffdf34c5d95b618d8211 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 203 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 203 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 203 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 203 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 203 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 203 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 203 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 203 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 203 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 203 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 203 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 203 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 203 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 203 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 203 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 203 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 203 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 203 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 203 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 203 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 203 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 203 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 203 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 203 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 203 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 203 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 203. -/
theorem checked : Rows 203 204 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row203

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
