import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row306
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 342 then (if j < 326 then (if j = 324 then 0x8038eaaa3fb7518007211e90cc8e1796ae6 else 0) else (if j = 326 then 0x80001b7a6664565682275f9ee8d2978b59c else 0)) else (if j < 375 then (if j = 342 then 0x8000133da3b737584d2c2f18b9977497184 else 0) else (if j < 403 then (if j = 375 then 0x803ff6fec92f19cc7a0217f6393a24cd498 else 0) else (if j = 403 then 0x800192abffdf9e12cd451aa4c9bad8bf508 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 306 orth unbiased (306 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 6 (fun d => checkPair 306 orth unbiased (306 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 306 pass both released edge tests. -/
theorem checked : Rows 306 307 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 6)] (by decide +kernel)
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
end Row306

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
