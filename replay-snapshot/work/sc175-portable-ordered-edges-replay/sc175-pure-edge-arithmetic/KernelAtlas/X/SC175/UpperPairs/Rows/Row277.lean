import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row277
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j < 397 then (if j = 316 then 0x80001a23ae9998821557a4f718d5573ad84 else 0) else (if j = 397 then 0x800018df5ca107ea18e5a6e458bceb482e6 else 0)) else (if j < 401 then (if j = 398 then 0x80064a0e9297a2b980018ba1f9ceb95712c else 0) else (if j = 401 then 0x8036438887ffdafb22227be28e31db56529 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 277 orth unbiased (277 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 277 orth unbiased (277 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 277 orth unbiased (277 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 277 orth unbiased (277 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 277 orth unbiased (277 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 277 orth unbiased (277 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 277 orth unbiased (277 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 277 orth unbiased (277 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 3 (fun d => checkPair 277 orth unbiased (277 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 277 pass both released edge tests. -/
theorem checked : Rows 277 278 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
end Row277

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
