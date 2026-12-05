import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row238
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 401 then (if j < 382 then (if j = 327 then 0x803c2a43265599317b048f0f650186827ff else 0) else (if j = 382 then 0x803ff48d33d2a2343f2e52171cc12061f6f else 0)) else (if j < 403 then (if j = 401 then 0x800016d4b1bd5e66d30c731d9a059d6f681 else 0) else (if j = 403 then 0x80001e0ffb390d12822d91e3e3410ebaeb2 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 238 orth unbiased (238 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 238 orth unbiased (238 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 238 orth unbiased (238 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 238 orth unbiased (238 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 238 orth unbiased (238 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 238 orth unbiased (238 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 238 orth unbiased (238 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 238 orth unbiased (238 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 238 orth unbiased (238 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 238 orth unbiased (238 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 10 (fun d => checkPair 238 orth unbiased (238 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 238 pass both released edge tests. -/
theorem checked : Rows 238 239 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row238

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
