import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row297
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 362 then (if j < 336 then (if j < 327 then (if j = 302 then 0x800018d9d9a61fd87d3d629f9b82645d9c4 else 0) else (if j = 327 then 0x803ff9d624632a43ca4436dfebf2209fd8c else 0)) else (if j < 346 then (if j = 336 then 0x800016129e6fe24756264d68797e7a4aa40 else 0) else (if j = 346 then 0x803ff926de8edaa5599e7d228745d28de0b else 0))) else (if j < 378 then (if j < 365 then (if j = 362 then 0x803ff587044c34166590979f57d5739e1ce else 0) else (if j = 365 then 0x803ff72a5d36e4f5d33b46221c7df19216f else 0)) else (if j < 397 then (if j = 378 then 0x803ff9316da89cc9917459f056a1ef6067d else 0) else (if j < 405 then (if j = 397 then 0x803ff6e9b45b3f68491e5d159847c97c567 else 0) else (if j = 405 then 0x803e37c516ffd045629e4522ef1a294b5a3 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 297 orth unbiased (297 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 297 orth unbiased (297 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 297 orth unbiased (297 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 297 orth unbiased (297 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 297 orth unbiased (297 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 297 orth unbiased (297 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 15 (fun d => checkPair 297 orth unbiased (297 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 297 pass both released edge tests. -/
theorem checked : Rows 297 298 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 15)] (by decide +kernel)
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
end Row297

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
