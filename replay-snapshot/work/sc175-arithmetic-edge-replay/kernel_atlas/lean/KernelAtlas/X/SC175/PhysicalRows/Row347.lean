import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row347

private def orth (j : Nat) : Nat := (if j < 181 then (if j < 116 then (if j < 51 then (if j < 29 then (if j < 23 then (if j = 11 then 0xd9f57490f7d6d6d4cbec50557ffd0247b49 else 0) else (if j = 23 then 0x7e8016f51e51f4b3bfa53c9615637f59770 else 0)) else (if j < 42 then (if j = 29 then 0xde30033fd53ed496b76c47f575b98525fff else 0) else (if j = 42 then 0xf135435bff3a56b49fb0473b06b50e29bd3 else 0))) else (if j < 86 then (if j < 85 then (if j = 51 then 0x9ebfdeaff50b24b79c01e3fa76d0dd2dd81 else 0) else (if j = 85 then 0xee36d51cabea58039bff3e9a2f58a647bca else 0)) else (if j < 112 then (if j = 86 then 0x79401718e33d78b4fb9944174487da40b80 else 0) else (if j = 112 then 0xa2796db6ff005aaa5554bf75f5ed1842209 else 0)))) else (if j < 135 then (if j < 132 then (if j < 120 then (if j = 116 then 0x7e7ead48fcd06646048ce7130ffd834ec77 else 0) else (if j = 120 then 0xa1401660bd52baf3d7bd2219f6ab9348f78 else 0)) else (if j < 134 then (if j = 132 then 0xebeb1423ff3153f5bb873b790669542e7dc else 0) else (if j = 134 then 0xe2f11433b02d5706d36c40fab429164cfff else 0))) else (if j < 156 then (if j < 152 then (if j = 135 then 0xd936d3b121e012e51bff4450dfe14c47781 else 0) else (if j = 152 then 0x84fff57962e4d43efcaa4453adfcedf696f else 0)) else (if j < 161 then (if j = 156 then 0x783ffec926e15cc60c54f1508f093742930 else 0) else (if j < 174 then (if j = 161 then 0x83fccd6cfec4638630d2cb92dffd116ecda else 0) else (if j = 174 then 0x950014d52d4579758f8e3bd6a7138839377 else 0)))))) else (if j < 269 then (if j < 221 then (if j < 209 then (if j < 196 then (if j = 181 then 0x823ff5a5abd7916e64df5ad1bf1906dd938 else 0) else (if j = 196 then 0xf5ad84bbff2796a4a7a239bd7664ef41fb4 else 0)) else (if j < 215 then (if j = 209 then 0x827ffd48c8dca2e604c5e8d61ec547470e7 else 0) else (if j = 215 then 0xeab67520c9dc57642bff30958fc10d59b83 else 0))) else (if j < 256 then (if j < 248 then (if j = 221 then 0x877ff5c4d5d9153f991d5f4dfcc4c3cfe70 else 0) else (if j = 248 then 0xdb3933990de951759bec4112ce516934fff else 0)) else (if j < 264 then (if j = 256 then 0x7cbff4c96de0d05f78fc630c5e08efda5d4 else 0) else (if j = 264 then 0xe2b2a2e7ff4b14551b914f34d78186117cb else 0)))) else (if j < 284 then (if j < 280 then (if j < 278 then (if j = 269 then 0xedebd483ff4a56e36f6e4234e8d9682078b else 0) else (if j = 278 then 0xdcb7e46cf8ea5634a7b743d7dd95123fbff else 0)) else (if j < 282 then (if j = 280 then 0xe6f74323f3381276df873f7bf465742e3ff else 0) else (if j = 282 then 0x89bffe0109d95736d4ebd114fdfcd44f1de else 0))) else (if j < 311 then (if j < 307 then (if j = 284 then 0x8cc017ed0b51b513eb6a36dca4574553fb2 else 0) else (if j = 307 then 0xe236442913eb15f3cfe533134e39384efff else 0)) else (if j < 335 then (if j = 311 then 0x9e8014790f5df934d7942c17c87f82506f3 else 0) else (if j < 341 then (if j = 335 then 0x817e7eb4e9dae175a07fe2518ffcf459507 else 0) else (if j = 341 then 0x897ff5d0f3dd581ee8ea4ad1dc68cde8e2f else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 355 then (if j < 341 then (if j = 280 then 0x8000181da7abdee8699b8b2067e9eb8c1b9 else 0) else (if j = 341 then 0x800019462363a898296b8ba8a6be1467de6 else 0)) else (if j < 377 then (if j = 355 then 0x8000182e81341ccab62b5e28c609e093e4b else 0) else (if j = 377 then 0x800015beb2749e289a04682755c62089e33 else 0))) else (if j < 402 then (if j < 396 then (if j = 391 then 0x8000193e5b43eaf5324d8c66d8797d6ca15 else 0) else (if j = 396 then 0x803ff97f286be416e8cf50f8705ec17069d else 0)) else (if j < 406 then (if j = 402 then 0x800013ae5ba24c0b7695741c07ee34905ff else 0) else (if j < 407 then (if j = 406 then 0x803ff991f7b0031e0d3073b0b72160566a5 else 0) else (if j = 407 then 0x8034484aac9967b988016c6d13568f6c26a else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 347 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 347 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 347 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 347 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 347 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 347 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 347 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 347 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 347 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 347 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 347 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 347 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 347 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 347 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 347 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 347 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 347 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 347 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 347 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 347 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 347 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 347 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 347 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 347 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 347 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 347 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 347. -/
theorem checked : Rows 347 348 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row347

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
