import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row353
private def orth (j : Nat) : Nat := (if j < 398 then (if j = 384 then 0x73fe5e0cd1ee0a0579f6ffd33e6d174bced else 0) else (if j = 398 then 0x8691893a0453df2ffc6d8e5e23a98de39e0 else 0))
private def unbiased (j : Nat) : Nat := (if j < 390 then (if j < 382 then (if j < 376 then (if j = 356 then 0x803ffa0dfea7d56919448a9f36e6895da2c else 0) else (if j = 376 then 0x803ff532368470298d08b3d97791998f1e0 else 0)) else (if j < 386 then (if j = 382 then 0x800019158b69abd73dfd8c1a074df687a49 else 0) else (if j = 386 then 0x803f64913fffdd07e9d46020ef89d9429ac else 0))) else (if j < 400 then (if j < 399 then (if j = 390 then 0x800018963ba817e929398224c9e59b86d7c else 0) else (if j = 399 then 0x803ff62ee862697605ecb619c8458f9d577 else 0)) else (if j < 402 then (if j = 400 then 0x803e93f5b0a03ff71d0e5febb43f947d12f else 0) else (if j < 406 then (if j = 402 then 0x803ffdf5cc6cc9a78a88f6e2f66103ae0a2 else 0) else (if j = 406 then 0x80001b126ba542287dfbbb27e8ecdf59219 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 353 orth unbiased (353 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 353 orth unbiased (353 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 353 orth unbiased (353 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 7 (fun d => checkPair 353 orth unbiased (353 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 353 pass both released edge tests. -/
theorem checked : Rows 353 354 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row353

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
