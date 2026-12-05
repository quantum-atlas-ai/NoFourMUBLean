import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row330
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 375 then (if j < 362 then (if j < 336 then (if j = 333 then 0x80001a5d5e9b96f7e635a29af8dd517f244 else 0) else (if j < 346 then (if j = 336 then 0x800017cdd5791c59ce1c8f5b69510493269 else 0) else (if j = 346 then 0x803ffbdd5081d61a05d0612ca72a1b72603 else 0))) else (if j < 365 then (if j = 362 then 0x803ff8a1b33c6a6b31c36b6718a9e76e618 else 0) else (if j < 372 then (if j = 365 then 0x803ff78d616ee6c9de1f8aeae6c4bf726ed else 0) else (if j = 372 then 0x803ff7668e3da5b55af26f623a0951bb55f else 0)))) else (if j < 396 then (if j < 383 then (if j = 375 then 0x80001852435bdc296e1c9624d6395484a67 else 0) else (if j < 384 then (if j = 383 then 0x8000164a1e6c9b7b86066c6599ada676a0a else 0) else (if j = 384 then 0x80001979c56ee53632439cdf96f57b76a81 else 0))) else (if j < 400 then (if j < 398 then (if j = 396 then 0x803fff6dd36c59a585a7fd1f15712f5da1c else 0) else (if j = 398 then 0x803ff77df88bb2168d37bb5d97a0f490a1d else 0)) else (if j < 405 then (if j = 400 then 0x803fa45190649dbffdf0b1d6b525c0f1cfe else 0) else (if j = 405 then 0x803e4459468c617573ff81571784d8807cf else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 330 orth unbiased (330 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 330 orth unbiased (330 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 330 orth unbiased (330 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 330 orth unbiased (330 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 14 (fun d => checkPair 330 orth unbiased (330 + (64 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 330 pass both released edge tests. -/
theorem checked : Rows 330 331 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
end Row330

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
