import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row063
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 327 then (if j = 170 then 0x800019ea4b69177776446bd8d64662a124e else 0) else (if j < 331 then (if j = 327 then 0x80001d7216906002d5987ee06975af6be44 else 0) else (if j = 331 then 0x803ffd29b860b1b76c86ce0de347756b1f8 else 0))) else (if j < 379 then (if j = 365 then 0x8000177dca1d310852c0495999ca858fa0d else 0) else (if j < 406 then (if j = 379 then 0x803b7833c100563e8d2c467206fd9dc754e else 0) else (if j = 406 then 0x8035ec399c82801f19864e13766201e8a55 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 63 orth unbiased (63 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 9 (fun d => checkPair 63 orth unbiased (63 + (336 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 63 pass both released edge tests. -/
theorem checked : Rows 63 64 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window304
  · exact window320
  · exact window336
end Row063

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
