import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row301
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 406 then (if j < 389 then (if j = 327 then 0x803c3ffda8f8e320203d44a1ff8de764176 else 0) else (if j = 389 then 0x803c4ffd1c4068753a0fb54e44bb5e719f6 else 0)) else (if j < 407 then (if j = 406 then 0x8006a93a228fc01b527a9229c6855d85608 else 0) else (if j = 407 then 0x8033a6e34cd08b7c0c015bd44c1ac9739b1 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 301 orth unbiased (301 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 301 orth unbiased (301 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 301 orth unbiased (301 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 301 orth unbiased (301 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 301 orth unbiased (301 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 301 orth unbiased (301 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 11 (fun d => checkPair 301 orth unbiased (301 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 301 pass both released edge tests. -/
theorem checked : Rows 301 302 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 11)] (by decide +kernel)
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
end Row301

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
