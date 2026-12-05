import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row298
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 397 then (if j < 377 then (if j < 370 then (if j = 316 then 0x800019b3a49658027d7892b8a9d99329d7d else 0) else (if j = 370 then 0x803ffd18d738b748756fcda1b8eb34188e0 else 0)) else (if j < 392 then (if j = 377 then 0x8000156a95949e67e5df91691a161e44576 else 0) else (if j = 392 then 0x803c97f39c4898a1875c8ebff791b03e13c else 0))) else (if j < 401 then (if j < 398 then (if j = 397 then 0x80001866f6998e99115e98a138d54253ac6 else 0) else (if j = 398 then 0x80058a12c59fa3e7e8018da55a86c54090e else 0)) else (if j < 403 then (if j = 401 then 0x803903f4deffd5dba5e06ce13f461c42543 else 0) else (if j = 403 then 0x803908dbff5fa291c9b267f77b0d7a415a8 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 298 orth unbiased (298 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 298 orth unbiased (298 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 298 orth unbiased (298 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 298 orth unbiased (298 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 298 orth unbiased (298 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 298 orth unbiased (298 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 14 (fun d => checkPair 298 orth unbiased (298 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 298 pass both released edge tests. -/
theorem checked : Rows 298 299 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
end Row298

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
