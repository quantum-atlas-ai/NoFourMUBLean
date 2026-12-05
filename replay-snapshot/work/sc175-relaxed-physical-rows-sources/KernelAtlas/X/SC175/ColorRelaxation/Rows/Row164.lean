import KernelAtlas.X.SC175.ColorRelaxation.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
open NoFourMUBs.KernelAtlas

namespace Row164
private def orth (j : Nat) : Nat := (if j < 287 then (if j = 259 then 0x3f34a7ab18e09763a51c41fa7c6c016a28e else 0) else (if j = 287 then 0x3ef1f6e14b37969e272e48a2760401d93d0 else 0))
private def unbiased (j : Nat) : Nat := (if j = 392 then 0x80001ea9e8041106d39aaae7132094ad2d3 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 164 orth unbiased (164 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 4 (fun d => checkPair 164 orth unbiased (164 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 164 pass both physical edge checks for the relaxed graph. -/
theorem checked : Rows 164 165 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row164

end NoFourMUBs.KernelAtlas.X.SC175.ColorRelaxation
