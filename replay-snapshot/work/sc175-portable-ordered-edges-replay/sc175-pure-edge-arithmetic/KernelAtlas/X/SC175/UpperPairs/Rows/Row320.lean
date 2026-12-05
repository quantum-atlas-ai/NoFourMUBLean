import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row320
private def orth (j : Nat) : Nat := (if j < 349 then (if j = 341 then 0x437b5597d23f5a9db4b73c747608e2ffd65 else 0) else (if j < 352 then (if j = 349 then 0x303e1533e13d946f44c5293ff5052af2d27 else 0) else (if j = 352 then 0x68c016b4e0f895ed60db445f1e18e9d7532 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 404 then (if j = 391 then 0x800017828d313189416862a289aa2c771dc else 0) else (if j = 404 then 0x800017119e86d03bbe928a97a8e1a09622b else 0))

private theorem window0 : allNat 16 (fun d => checkPair 320 orth unbiased (320 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 320 orth unbiased (320 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 320 orth unbiased (320 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 320 orth unbiased (320 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 320 orth unbiased (320 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 8 (fun d => checkPair 320 orth unbiased (320 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 320 pass both released edge tests. -/
theorem checked : Rows 320 321 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row320

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
