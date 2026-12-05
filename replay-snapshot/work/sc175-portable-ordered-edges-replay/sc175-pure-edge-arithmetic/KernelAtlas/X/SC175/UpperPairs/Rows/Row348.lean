import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row348
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 382 then (if j < 365 then (if j < 361 then (if j = 349 then 0x803ffc061065d079b1e566e3a5237e57a07 else 0) else (if j < 364 then (if j = 361 then 0x803ff5edd64d2af72f01a19c28de6076d45 else 0) else (if j = 364 then 0x803ff9365267292b28698f5bc12f6688635 else 0))) else (if j < 369 then (if j = 365 then 0x803f0571a83ca1aefe31649dc31619ffdb5 else 0) else (if j < 370 then (if j = 369 then 0x803ffb59ee9513257a5758a1820f5687e8f else 0) else (if j = 370 then 0x803ff5e16a4e3b4b655a48171843ec1fef4 else 0)))) else (if j < 396 then (if j < 392 then (if j = 382 then 0x800019ce1e80ea754d73902528865261976 else 0) else (if j < 393 then (if j = 392 then 0x80001ac2208e18842a65a16865b5cb5da47 else 0) else (if j = 393 then 0x800ac83955657ff545b843e4859f009e1ca else 0))) else (if j < 399 then (if j < 397 then (if j = 396 then 0x803ffb0a07ca8db6c1825fe1c2971d7d2ae else 0) else (if j = 397 then 0x800015fe74b3956bd8f38e1e8293318ddd3 else 0)) else (if j < 401 then (if j = 399 then 0x803f386d446512f7e3e65bd6a47e5c6b7ff else 0) else (if j = 401 then 0x800018ad656d5a595ac08ae2e5cdd471e99 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 348 orth unbiased (348 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 348 orth unbiased (348 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 348 orth unbiased (348 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 12 (fun d => checkPair 348 orth unbiased (348 + (48 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 348 pass both released edge tests. -/
theorem checked : Rows 348 349 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
end Row348

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
