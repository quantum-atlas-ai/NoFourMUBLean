import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row130
private def orth (j : Nat) : Nat := (if j < 257 then (if j < 207 then (if j < 140 then (if j < 137 then (if j = 133 then 0x177bdee9d6444c4ef4deffcb369530e60e1 else 0) else (if j = 137 then 0x6bc3ffd6156093eb907f30d23c9aafb4d8 else 0)) else (if j < 148 then (if j = 140 then 0x273a3f31382cff54b128f00d43dbff41d6f else 0) else (if j = 148 then 0x16338e65a95f44fe4d5fffd344d139e94bc else 0))) else (if j < 227 then (if j < 216 then (if j = 207 then 0x6a401e594efe83d6b538f28adf55b13612c else 0) else (if j = 216 then 0x7f3ff4bd464eb924d78b711603bb6c43376 else 0)) else (if j < 242 then (if j = 227 then 0x23f96e5cf740bff4ad46fa1213bfb24a12f else 0) else (if j = 242 then 0x34bbbf2953257ff5b8e0f20f0547f424172 else 0)))) else (if j < 356 then (if j < 300 then (if j < 285 then (if j = 257 then 0x7e3ff37d31573d244baf6610c3e7ad3bbca else 0) else (if j = 285 then 0x7e3ff34bb3423c55e5356d7a5427c824144 else 0)) else (if j < 320 then (if j = 300 then 0x8c7ff46f6a23bc17e5334e37e5ebd126d64 else 0) else (if j = 320 then 0x78fff3bf6a4c7ae5696e6c38d4b3933b517 else 0))) else (if j < 376 then (if j < 372 then (if j = 356 then 0x6dc01d9d5ee5ca078922e44f0e05f133541 else 0) else (if j = 372 then 0x87bff2f8f94ebd0547ef5a54a3d7e9283cf else 0)) else (if j < 399 then (if j = 376 then 0x8e3ff36fd038fb9720f05a79a433e31c59d else 0) else (if j < 403 then (if j = 399 then 0x833ff3736c367bf77144447b24e3c847120 else 0) else (if j = 403 then 0x5dd3099bd8c95920050abad30bad15ab538 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 401 then (if j < 399 then (if j = 365 then 0x8000168a272e6f27b69f5d6466fa4f7a250 else 0) else (if j = 399 then 0x80001aba0d6e1b25a67294daf9b9c95f24b else 0)) else (if j < 406 then (if j = 401 then 0x803ff6aca7e0520926c4759945b2c5662cd else 0) else (if j = 406 then 0x8039e71171ffc3aaa5e84d217e82483bdde else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 130 orth unbiased (130 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 6 (fun d => checkPair 130 orth unbiased (130 + (272 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 130 pass both released edge tests. -/
theorem checked : Rows 130 131 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window240
  · exact window256
  · exact window272
end Row130

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
