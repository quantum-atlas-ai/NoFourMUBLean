import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row303
private def orth (j : Nat) : Nat := (if j = 397 then 0xbedeb60af78e92af7c4496df4ad7c200539 else 0)
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 375 then (if j = 368 then 0x803ff2f8a8b59b29bfa37c990dd90334334 else 0) else (if j < 385 then (if j = 375 then 0x803ffbb8bd4abd6589f4e1d806aeec49d3b else 0) else (if j = 385 then 0x803f20060be00c07d7bf7b991cc5313ef25 else 0))) else (if j < 404 then (if j < 398 then (if j = 392 then 0x80001d19d72ad5368b4396a5b48d21a5672 else 0) else (if j = 398 then 0x803d7ffcdcb812ba5484ed2d05b4f45dda4 else 0)) else (if j < 407 then (if j = 404 then 0x803cfd660e4d001e85c2f818b641184dab6 else 0) else (if j = 407 then 0x80357a4d50dba738f00176a9abe1726cd6f else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 303 orth unbiased (303 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 303 orth unbiased (303 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 303 orth unbiased (303 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 303 orth unbiased (303 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 303 orth unbiased (303 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 303 orth unbiased (303 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 9 (fun d => checkPair 303 orth unbiased (303 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 303 pass both released edge tests. -/
theorem checked : Rows 303 304 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 9)] (by decide +kernel)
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
end Row303

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
