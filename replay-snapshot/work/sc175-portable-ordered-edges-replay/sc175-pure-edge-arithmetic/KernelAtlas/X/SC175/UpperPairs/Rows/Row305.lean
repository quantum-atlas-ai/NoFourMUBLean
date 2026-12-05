import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row305
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 332 then (if j < 324 then (if j = 309 then 0x80001e8a70470b562e92e0ee8600f443614 else 0) else (if j = 324 then 0x80001a73a48b5821c9a0a03a88e9802e565 else 0)) else (if j < 379 then (if j = 332 then 0x803ffc34b561783505f6d663c7630c388a5 else 0) else (if j = 379 then 0x803f5d75750075195187cc5db80339360e3 else 0))) else (if j < 401 then (if j < 397 then (if j = 386 then 0x800017252da497cada4789af67157f7bdb0 else 0) else (if j = 397 then 0x80001842bf63587acd6a8f24b971a2639ec else 0)) else (if j < 405 then (if j = 401 then 0x8031990001caab174e11826c8b89565a98e else 0) else (if j = 405 then 0x8000164a33cbe720a272bb2928ee483ad14 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 305 orth unbiased (305 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 305 orth unbiased (305 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 305 orth unbiased (305 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 305 orth unbiased (305 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 305 orth unbiased (305 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 305 orth unbiased (305 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 7 (fun d => checkPair 305 orth unbiased (305 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 305 pass both released edge tests. -/
theorem checked : Rows 305 306 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 7)] (by decide +kernel)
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
end Row305

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
