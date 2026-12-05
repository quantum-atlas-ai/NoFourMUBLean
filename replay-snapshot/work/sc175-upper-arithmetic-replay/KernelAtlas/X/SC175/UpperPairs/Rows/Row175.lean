import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row175
private def orth (j : Nat) : Nat := (if j = 178 then 0x488016b4b1351d9deb7b142528f01bde38f else 0)
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 389 then (if j = 382 then 0x803ffc01bd67bf426917dc0d526b1d80604 else 0) else (if j = 389 then 0x803ff90d08b34e143bfa3e151d09686836e else 0)) else (if j < 393 then (if j = 392 then 0x80001b9d535b5fa5c2f08ca566397391232 else 0) else (if j < 407 then (if j = 393 then 0x80001be99c62b253d9c56ba0ea45b76ee41 else 0) else (if j = 407 then 0x803dd80682716867715752d9244966ab7ff else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 175 orth unbiased (175 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 9 (fun d => checkPair 175 orth unbiased (175 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 175 pass both released edge tests. -/
theorem checked : Rows 175 176 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 9)] (by decide +kernel)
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
end Row175

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
