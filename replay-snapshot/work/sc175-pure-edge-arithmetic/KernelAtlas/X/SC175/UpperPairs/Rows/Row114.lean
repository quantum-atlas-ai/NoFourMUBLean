import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row114
private def orth (j : Nat) : Nat := (if j = 398 then 0xb49f8abe1782175ef001a4a4c9316417f15 else 0)
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j < 368 then (if j = 315 then 0x80001bf2155e10c65ad69130aa596c54161 else 0) else (if j < 375 then (if j = 368 then 0x803ffc783300761b8e6ae2a5a8b70525854 else 0) else (if j = 375 then 0x803ff4f28652dffd819352bc26515abe50d else 0))) else (if j < 403 then (if j < 397 then (if j = 393 then 0x80001c3dda6f742385378922f84d7c71a58 else 0) else (if j = 397 then 0x803f2870cced645c78016f351e94ff5ace4 else 0)) else (if j < 407 then (if j = 403 then 0x800014efb8c7d9e3198b43e3a86677b0566 else 0) else (if j = 407 then 0x803980dabe86214ffce1c1699728f221f1e else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 114 orth unbiased (114 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 6 (fun d => checkPair 114 orth unbiased (114 + (288 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 114 pass both released edge tests. -/
theorem checked : Rows 114 115 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window288
end Row114

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
