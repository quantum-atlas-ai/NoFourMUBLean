import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row221

private def orth (j : Nat) : Nat := (if j < 153 then (if j < 52 then (if j < 20 then (if j < 10 then (if j < 8 then (if j = 3 then 0xf13b0423ff4b8f74afaa42f7d2d1366cfdb else 0) else (if j = 8 then 0x773ff558aeeb4edd660965525de50ffd0ca else 0)) else (if j < 15 then (if j = 10 then 0xcff8344fc243ce4ed5834e7ff38d5fde90c else 0) else (if j = 15 then 0xa584351b81463ff3355531fe137b9363958 else 0))) else (if j < 34 then (if j < 28 then (if j = 20 then 0x707ffe5cca58d4ce2568f65a742d4ad34dd else 0) else (if j = 28 then 0xf3f7550bd9600b9377cf2dfc6379794b7ff else 0)) else (if j < 37 then (if j = 34 then 0xe878f5cfff1b526ec14c407ee454d3ed175 else 0) else (if j < 39 then (if j = 37 then 0xe278a593ff3dcd4e6539453ef32920eed57 else 0) else (if j = 39 then 0x713fffa89555d25e3d76ee58b51129f0c8c else 0))))) else (if j < 95 then (if j < 87 then (if j < 64 then (if j = 52 then 0xddfd9407d37bccd443604d39145d5633fff else 0) else (if j = 64 then 0x4b45e9f4e7e3f3b005d240de7ce776644d6 else 0)) else (if j < 89 then (if j = 87 then 0x9d4014dfc531bfd32d762bbd9477b8700e3 else 0) else (if j = 89 then 0x7e3ff59c6fe08f8dea36410ddf7529f1156 else 0))) else (if j < 106 then (if j < 101 then (if j = 95 then 0x5c8387f001d038f2a28d355c5dff39704ed else 0) else (if j = 101 then 0x76bffedd1b57137d6d3fd6e0a638edd28d7 else 0)) else (if j < 121 then (if j = 106 then 0x7fbe45804def8f5df6244d8fdebd0effd11 else 0) else (if j < 138 then (if j = 121 then 0xd2b8d50ffe4f0bcd85664a36c43d59ffd04 else 0) else (if j = 138 then 0x8c42e62b763f7c53057d437ff423914f51e else 0)))))) else (if j < 334 then (if j < 227 then (if j < 198 then (if j < 173 then (if j = 153 then 0x7b7ff63cf0df0c1dd1d15858fd3d67ea4b1 else 0) else (if j = 173 then 0xaa4065739c2bbff451481dfc84d39a6156e else 0)) else (if j < 207 then (if j = 198 then 0x87bff65880e753cddd9b40587ec516e0131 else 0) else (if j = 207 then 0xebfa432bff608ab4f7cd43bd016d9a67391 else 0))) else (if j < 285 then (if j < 242 then (if j = 227 then 0x787ffded0d6c0f6ce199d461852944cd8d4 else 0) else (if j = 242 then 0x7e3ffee9024d9a7dacfdd8577684e2e9cfd else 0)) else (if j < 300 then (if j = 285 then 0xd03c93cbff40cd5e9d905bfcb2fd26f7d02 else 0) else (if j < 320 then (if j = 300 then 0xd477c4cbf634115df1774476f5892bffcf5 else 0) else (if j = 320 then 0xc7bff39bfa4e4a9ea995563cb36582f5caa else 0))))) else (if j < 356 then (if j < 346 then (if j < 343 then (if j = 334 then 0x7ebde5b89bd6103cee60554b1e1526ffd51 else 0) else (if j = 343 then 0xad4445eb86313f13e95022bff4636c5f177 else 0)) else (if j < 347 then (if j = 346 then 0xc045c42b863abff4916315bb44635484d78 else 0) else (if j = 347 then 0x78fff5f4dfcc4c3cfe705c4d5d9153f991d else 0))) else (if j < 362 then (if j < 360 then (if j = 356 then 0xd8bee323d2814fc47349523ff3618136388 else 0) else (if j = 360 then 0x7e7ff5c0b4f30fce05935a5c4dcd0debca3 else 0)) else (if j < 376 then (if j = 362 then 0x81c0d67bb83cfff1cd46477dc3a7f54c4f8 else 0) else (if j < 399 then (if j = 376 then 0xd576250bf945127db51d52b5e41cf9ffd59 else 0) else (if j = 399 then 0xdd3c4493f4384dbf51583b3ff4513ef44f2 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 378 then (if j = 365 then 0x800018c17d4d2cf8523c915b683e688a166 else 0) else (if j < 391 then (if j = 378 then 0x80001aeab376e314796991e9562ea45599f else 0) else (if j = 391 then 0x800018fa9a16ec192dc19563068dcd78e27 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 221 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 221 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 221 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 221 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 221 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 221 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 221 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 221 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 221 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 221 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 221 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 221 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 221 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 221 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 221 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 221 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 221 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 221 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 221 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 221 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 221 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 221 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 221 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 221 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 221 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 221 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 221. -/
theorem checked : Rows 221 222 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row221

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
