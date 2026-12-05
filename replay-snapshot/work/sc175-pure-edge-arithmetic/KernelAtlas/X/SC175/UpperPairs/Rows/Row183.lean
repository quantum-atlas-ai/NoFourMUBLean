import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row183
private def orth (j : Nat) : Nat := (if j < 285 then (if j < 242 then (if j < 216 then (if j = 207 then 0x81001ce17bf3c0a665daef8c0f45204a966 else 0) else (if j < 227 then (if j = 216 then 0x77bff5e5175d39d3b372521912d77067366 else 0) else (if j = 227 then 0x2275bc61014d7ff419aef15443835b67d1c else 0))) else (if j < 249 then (if j = 242 then 0x2ff87d795f313ff5093fea90a53ba741152 else 0) else (if j < 257 then (if j = 249 then 0x10736cc57365431f81b5eb97947938ffc84 else 0) else (if j = 257 then 0x787ff4a90b65fd133f9545541363b05a3ba else 0)))) else (if j < 372 then (if j < 300 then (if j = 285 then 0x837e851fff3bfb838d2f79f7f4cbb417d56 else 0) else (if j < 320 then (if j = 300 then 0x903ff547e71c7cc57d2b5537c66fd617562 else 0) else (if j = 320 then 0x803ff593eb4539f20d7980f70537882312c else 0))) else (if j < 376 then (if j = 372 then 0x833ff3a0da617c049bd43b1713c7ed40fc2 else 0) else (if j < 399 then (if j = 376 then 0x90be94bfff37fa0594ee69f724f3c70f5a8 else 0) else (if j = 399 then 0x86bff487cd337b850d4a5239e56bc33392e else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 399 then (if j < 385 then (if j = 365 then 0x8000163a1e2d318852733fe74672ae8961f else 0) else (if j < 393 then (if j = 385 then 0x803c600690ba24666aa731abd37f70a9d88 else 0) else (if j = 393 then 0x803ffb3d4951fc12d62b70a09cb21960170 else 0))) else (if j < 406 then (if j < 401 then (if j = 399 then 0x800019b1ee725cc6ea5860df9856079361b else 0) else (if j = 401 then 0x803ff72cb6e611182acb529e655ed3776c9 else 0)) else (if j < 407 then (if j = 406 then 0x803a381d7bf9c01a460534236eda4c549a5 else 0) else (if j = 407 then 0x8007a916a7905c2c400189e1c785bd6e666 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 183 orth unbiased (183 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 1 (fun d => checkPair 183 orth unbiased (183 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 183 pass both released edge tests. -/
theorem checked : Rows 183 184 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 1)] (by decide +kernel)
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
end Row183

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
