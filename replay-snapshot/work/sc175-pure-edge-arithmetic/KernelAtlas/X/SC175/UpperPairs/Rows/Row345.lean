import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row345
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 383 then (if j < 371 then (if j < 365 then (if j = 357 then 0x803ffaa1013d7da7c997f4e0f8f2c8148c9 else 0) else (if j = 365 then 0x803ff07ea50ca5ab1bead0e396c52e17348 else 0)) else (if j < 382 then (if j = 371 then 0x80001672559ce166a9db73e5e8a1ef89d94 else 0) else (if j = 382 then 0x803ff2b4f4d061b6d74f869e8d54c02e331 else 0))) else (if j < 401 then (if j < 398 then (if j = 383 then 0x803ff5d2d94350cf5dc25bf9e5c94eb994d else 0) else (if j = 398 then 0x803c5fcdd654927c1cb7ffda55fd1553e79 else 0)) else (if j < 404 then (if j = 401 then 0x800019e1f5a41433f6c393258aed1e3f686 else 0) else (if j < 406 then (if j = 404 then 0x803ffdfc8d9b8a197a87d9b4971536564fd else 0) else (if j = 406 then 0x802adcdd8796801cb9b9bda6c92168425e5 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 345 orth unbiased (345 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 345 orth unbiased (345 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 345 orth unbiased (345 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 15 (fun d => checkPair 345 orth unbiased (345 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 345 pass both released edge tests. -/
theorem checked : Rows 345 346 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row345

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
