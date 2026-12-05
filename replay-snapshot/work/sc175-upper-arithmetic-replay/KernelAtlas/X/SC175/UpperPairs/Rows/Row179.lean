import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row179
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 382 then (if j = 326 then 0x80001e6ea25c8a854e55d0e7a60ce064650 else 0) else (if j = 382 then 0x803ffbd16550bea3c98ae015d4fb1762147 else 0)) else (if j < 393 then (if j = 392 then 0x80001b6d3c5ce0d646d78867a6618e8e605 else 0) else (if j = 393 then 0x80001cfdd6666f4209dd7f232ad5785ba37 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 179 orth unbiased (179 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 5 (fun d => checkPair 179 orth unbiased (179 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 179 pass both released edge tests. -/
theorem checked : Rows 179 180 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 5)] (by decide +kernel)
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
end Row179

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
