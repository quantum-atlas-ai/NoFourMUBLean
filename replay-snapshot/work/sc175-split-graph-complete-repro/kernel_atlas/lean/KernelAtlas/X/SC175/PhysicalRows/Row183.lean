import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row183

private def orth (j : Nat) : Nat := (if j < 137 then (if j < 48 then (if j < 28 then (if j < 10 then (if j = 3 then 0x84401c391cdc88861259f510de3cd95ad4c else 0) else (if j < 20 then (if j = 10 then 0x887fa443ff38bd84452560fdc4bf9e2c921 else 0) else (if j = 20 then 0x2db2dc291d4dbfd48d83ffd2f4570e5fd2f else 0))) else (if j < 37 then (if j < 34 then (if j = 28 then 0x60001d40fdf2480669d1f2cfcdad8858ce3 else 0) else (if j = 34 then 0x863bb47bc836b816113c46b5b537ff3157a else 0)) else (if j < 39 then (if j = 37 then 0x8afe646bff3ffaa4c90b50ba6443e02b97a else 0) else (if j = 39 then 0x32b57c053b487fd4b179ffd4b5eb014d507 else 0)))) else (if j < 101 then (if j < 81 then (if j < 52 then (if j = 48 then 0x787ff5c5303e3d33cba1751282bb3f5d3a4 else 0) else (if j = 52 then 0x7b401c88fbd4ce267a11dc551d89505712f else 0)) else (if j < 98 then (if j = 81 then 0x13f65da1da60c43f9114ffd3c42905fa0cd else 0) else (if j = 98 then 0x717ff53ce56afbe2f7a64bd9c1d7da5d771 else 0))) else (if j < 129 then (if j < 121 then (if j = 101 then 0x1ff63db1123f7ff41980e9d3c407cc4e917 else 0) else (if j = 121 then 0x90fff56ffc39fa73d1276778853ba419184 else 0)) else (if j < 133 then (if j = 129 then 0x833ff59ce9433b647fcf6c99122b7949f94 else 0) else (if j = 133 then 0x1bb61c95a95a0b6ffd15f14e372169db4ba else 0))))) else (if j < 249 then (if j < 207 then (if j < 140 then (if j = 137 then 0xc362d3d4a69887ffd3ce10ff4e1e4ebcb2 else 0) else (if j < 148 then (if j = 140 then 0x22b6dd5d4236bff4058de48fc39fb560d53 else 0) else (if j = 148 then 0x13701d05716a438ffd6ffe13551d67e4c91 else 0))) else (if j < 227 then (if j < 216 then (if j = 207 then 0x81001ce17bf3c0a665daef8c0f45204a966 else 0) else (if j = 216 then 0x77bff5e5175d39d3b372521912d77067366 else 0)) else (if j < 242 then (if j = 227 then 0x2275bc61014d7ff419aef15443835b67d1c else 0) else (if j = 242 then 0x2ff87d795f313ff5093fea90a53ba741152 else 0)))) else (if j < 320 then (if j < 285 then (if j < 257 then (if j = 249 then 0x10736cc57365431f81b5eb97947938ffc84 else 0) else (if j = 257 then 0x787ff4a90b65fd133f9545541363b05a3ba else 0)) else (if j < 300 then (if j = 285 then 0x837e851fff3bfb838d2f79f7f4cbb417d56 else 0) else (if j = 300 then 0x903ff547e71c7cc57d2b5537c66fd617562 else 0))) else (if j < 376 then (if j < 372 then (if j = 320 then 0x803ff593eb4539f20d7980f70537882312c else 0) else (if j = 372 then 0x833ff3a0da617c049bd43b1713c7ed40fc2 else 0)) else (if j < 399 then (if j = 376 then 0x90be94bfff37fa0594ee69f724f3c70f5a8 else 0) else (if j = 399 then 0x86bff487cd337b850d4a5239e56bc33392e else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 399 then (if j < 385 then (if j = 365 then 0x8000163a1e2d318852733fe74672ae8961f else 0) else (if j < 393 then (if j = 385 then 0x803c600690ba24666aa731abd37f70a9d88 else 0) else (if j = 393 then 0x803ffb3d4951fc12d62b70a09cb21960170 else 0))) else (if j < 406 then (if j < 401 then (if j = 399 then 0x800019b1ee725cc6ea5860df9856079361b else 0) else (if j = 401 then 0x803ff72cb6e611182acb529e655ed3776c9 else 0)) else (if j < 407 then (if j = 406 then 0x803a381d7bf9c01a460534236eda4c549a5 else 0) else (if j = 407 then 0x8007a916a7905c2c400189e1c785bd6e666 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 183 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 183 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 183 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 183 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 183 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 183 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 183 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 183 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 183 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 183 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 183 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 183 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 183 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 183 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 183 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 183 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 183 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 183 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 183 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 183 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 183 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 183 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 183 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 183 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 183 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 183 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 183. -/
theorem checked : Rows 183 184 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row183

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
