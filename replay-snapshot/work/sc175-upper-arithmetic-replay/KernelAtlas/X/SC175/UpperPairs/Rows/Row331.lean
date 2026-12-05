import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row331
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 350 then (if j < 340 then (if j = 333 then 0x803fff7c74b88fa5d65be4eb77b9286f4e3 else 0) else (if j < 348 then (if j = 340 then 0x803ffd04811332d9666cccdff7071967457 else 0) else (if j = 348 then 0x803ff4cae210bef8fd7d4b1789fbf569d41 else 0))) else (if j < 387 then (if j < 355 then (if j = 350 then 0x803ff3ab396f1dfcf10568b4c49103e1d63 else 0) else (if j = 355 then 0x800019c16547231a4e4ba453651e6d9c614 else 0)) else (if j < 393 then (if j = 387 then 0x800018b13660a5d9626797d8050e7e9dde9 else 0) else (if j = 393 then 0x803ffc7140413270d744335886ada9b0795 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 331 orth unbiased (331 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 331 orth unbiased (331 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 331 orth unbiased (331 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 331 orth unbiased (331 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 13 (fun d => checkPair 331 orth unbiased (331 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 331 pass both released edge tests. -/
theorem checked : Rows 331 332 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row331

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
