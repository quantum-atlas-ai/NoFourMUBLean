import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row291
private def orth (j : Nat) : Nat := (if j < 366 then (if j < 336 then (if j = 325 then 0x8f3ff2f34350d3674bb463f85389623dfb1 else 0) else (if j < 348 then (if j = 336 then 0xf9f86ffd79cc9596047cf9c70e050b555c8 else 0) else (if j = 348 then 0x82bff4d5333d7c8423d42e50e75fc846781 else 0))) else (if j < 384 then (if j < 371 then (if j = 366 then 0xda37a4a53cdd51943bff3ed07f2138527b4 else 0) else (if j = 371 then 0x847ff44b923311f6bbc3457d12cd434d3f1 else 0)) else (if j < 401 then (if j = 384 then 0xc8b7252122c956742fff48130fb90762b31 else 0) else (if j = 401 then 0xd973130107de56257fff5c569f7cd443367 else 0))))
private def unbiased (j : Nat) : Nat := (if j = 393 then 0x803e6b4a1475bff4b01a6eade0572b6728b else 0)

private theorem window0 : allNat 16 (fun d => checkPair 291 orth unbiased (291 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 291 orth unbiased (291 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 291 orth unbiased (291 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 291 orth unbiased (291 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 291 orth unbiased (291 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 291 orth unbiased (291 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 291 orth unbiased (291 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 5 (fun d => checkPair 291 orth unbiased (291 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 291 pass both released edge tests. -/
theorem checked : Rows 291 292 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
end Row291

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
