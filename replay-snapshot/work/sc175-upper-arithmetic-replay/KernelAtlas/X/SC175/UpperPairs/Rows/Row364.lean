import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row364
private def orth (j : Nat) : Nat := (if j < 384 then (if j = 371 then 0x3536d5274c4d4f4ffd434dbf84117dcc120 else 0) else (if j = 384 then 0x73fff5d8bfe7919f4d42321dfef91ce38f1 else 0))
private def unbiased (j : Nat) : Nat := (if j < 390 then (if j < 384 then (if j < 372 then (if j = 365 then 0x803ff7515a5b289a0e596d2bf6997e7ba7b else 0) else (if j = 372 then 0x803ff852172b26952f7558209c41c9b00fd else 0)) else (if j < 389 then (if j = 384 then 0x80001a0ddd7f65a5d1d686a197266981994 else 0) else (if j = 389 then 0x800018f1fa601aa95e4968e1a906458f181 else 0))) else (if j < 402 then (if j < 391 then (if j = 390 then 0x800019c1a1b1e107e51e825c4a123c7f576 else 0) else (if j = 391 then 0x803ff62d922aa2ef463ab21326720ff9476 else 0)) else (if j < 405 then (if j = 402 then 0x803bd37fff9c8fc839a688b5748ac66410f else 0) else (if j = 405 then 0x8037b525538e5e1533ff7217b6f1487ffb9 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 364 orth unbiased (364 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 364 orth unbiased (364 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 12 (fun d => checkPair 364 orth unbiased (364 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 364 pass both released edge tests. -/
theorem checked : Rows 364 365 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row364

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
