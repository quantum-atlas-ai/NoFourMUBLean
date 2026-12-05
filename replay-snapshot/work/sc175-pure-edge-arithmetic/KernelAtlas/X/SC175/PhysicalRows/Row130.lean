import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row130

private def orth (j : Nat) : Nat := (if j < 137 then (if j < 52 then (if j < 34 then (if j < 20 then (if j < 10 then (if j = 3 then 0x6f001decfdebc92651b3f94ebec16241d16 else 0) else (if j = 10 then 0x83bff28ba6433d56d52154bf7447a23c911 else 0)) else (if j < 28 then (if j = 20 then 0x33750d712348bea53528ffd1d4e34149147 else 0) else (if j = 28 then 0x4bc16ec8d6ffc9568d41f94e7dfa03414af else 0))) else (if j < 39 then (if j < 37 then (if j = 34 then 0x843c33836c39b7f82546447674bfff39974 else 0) else (if j = 37 then 0x877ff2bfbb453ae72d07467ca3a3f435d69 else 0)) else (if j < 48 then (if j = 39 then 0x37f74d35433f3f455d29ffd3764b373512d else 0) else (if j = 48 then 0x807ff4696034fc450bae8d4fc3e73a3d7a7 else 0)))) else (if j < 101 then (if j < 81 then (if j < 74 then (if j = 52 then 0x66c01e40dbe70d76c571e5532e09d13b4fa else 0) else (if j = 74 then 0x20bfff45e05c8c7cdcdffcd1f4751be4526 else 0)) else (if j < 98 then (if j = 81 then 0x1939ef5e0b53476de4e1ffd363fcd7fb509 else 0) else (if j = 98 then 0x783ff415115b3be3dfc86c96c283d13c780 else 0))) else (if j < 129 then (if j < 121 then (if j = 101 then 0x27f83f111635be45052bec52d453ff34d3b else 0) else (if j = 121 then 0x8bbff42b874039d6a5285a7934cba52bd7e else 0)) else (if j < 133 then (if j = 129 then 0x8a7ff4792534bab563e78796e32b6d29398 else 0) else (if j = 133 then 0x177bdee9d6444c4ef4deffcb369530e60e1 else 0))))) else (if j < 285 then (if j < 216 then (if j < 148 then (if j < 140 then (if j = 137 then 0x6bc3ffd6156093eb907f30d23c9aafb4d8 else 0) else (if j = 140 then 0x273a3f31382cff54b128f00d43dbff41d6f else 0)) else (if j < 207 then (if j = 148 then 0x16338e65a95f44fe4d5fffd344d139e94bc else 0) else (if j = 207 then 0x6a401e594efe83d6b538f28adf55b13612c else 0))) else (if j < 242 then (if j < 227 then (if j = 216 then 0x7f3ff4bd464eb924d78b711603bb6c43376 else 0) else (if j = 227 then 0x23f96e5cf740bff4ad46fa1213bfb24a12f else 0)) else (if j < 257 then (if j = 242 then 0x34bbbf2953257ff5b8e0f20f0547f424172 else 0) else (if j = 257 then 0x7e3ff37d31573d244baf6610c3e7ad3bbca else 0)))) else (if j < 372 then (if j < 320 then (if j < 300 then (if j = 285 then 0x7e3ff34bb3423c55e5356d7a5427c824144 else 0) else (if j = 300 then 0x8c7ff46f6a23bc17e5334e37e5ebd126d64 else 0)) else (if j < 356 then (if j = 320 then 0x78fff3bf6a4c7ae5696e6c38d4b3933b517 else 0) else (if j = 356 then 0x6dc01d9d5ee5ca078922e44f0e05f133541 else 0))) else (if j < 399 then (if j < 376 then (if j = 372 then 0x87bff2f8f94ebd0547ef5a54a3d7e9283cf else 0) else (if j = 376 then 0x8e3ff36fd038fb9720f05a79a433e31c59d else 0)) else (if j < 403 then (if j = 399 then 0x833ff3736c367bf77144447b24e3c847120 else 0) else (if j = 403 then 0x5dd3099bd8c95920050abad30bad15ab538 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 401 then (if j < 399 then (if j = 365 then 0x8000168a272e6f27b69f5d6466fa4f7a250 else 0) else (if j = 399 then 0x80001aba0d6e1b25a67294daf9b9c95f24b else 0)) else (if j < 406 then (if j = 401 then 0x803ff6aca7e0520926c4759945b2c5662cd else 0) else (if j = 406 then 0x8039e71171ffc3aaa5e84d217e82483bdde else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 130 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 130 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 130 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 130 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 130 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 130 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 130 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 130 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 130 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 130 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 130 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 130 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 130 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 130 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 130 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 130 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 130 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 130 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 130 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 130 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 130 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 130 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 130 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 130 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 130 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 130 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 130. -/
theorem checked : Rows 130 131 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row130

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
