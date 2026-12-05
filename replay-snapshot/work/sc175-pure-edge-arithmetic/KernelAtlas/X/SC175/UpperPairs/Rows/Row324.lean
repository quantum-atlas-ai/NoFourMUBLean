import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row324
private def orth (j : Nat) : Nat := (if j < 386 then (if j = 331 then 0x4a4d3b16184c001d0eb0de16b5194f3ab9d else 0) else (if j < 404 then (if j = 386 then 0xc3ef66d97699bff718aafa5f504bad271c7 else 0) else (if j = 404 then 0x73e0faea8f51801f35a3c2e7b711563129d else 0)))
private def unbiased (j : Nat) : Nat := (if j < 383 then (if j < 348 then (if j < 329 then (if j = 326 then 0x80001ec67e59cb85964ced2915b8f83fe56 else 0) else (if j = 329 then 0x803bf2a4fcc7df187b2ea2a28c650300732 else 0)) else (if j < 357 then (if j = 348 then 0x8000177ddc37acc99e33b61aa5a63f6ca23 else 0) else (if j < 382 then (if j = 357 then 0x803ff21f15835cae5cf781bab2e909b01cc else 0) else (if j = 382 then 0x803ffbc55547b7f5b9afd8d96763133f51f else 0)))) else (if j < 393 then (if j < 389 then (if j = 383 then 0x803ff244e2c8dc48a37f935fcd58fe0db2d else 0) else (if j = 389 then 0x803ff564b7b9db66eb99885fad151d1f307 else 0)) else (if j < 397 then (if j = 393 then 0x80001b8e828898329e4f96a75afd213a268 else 0) else (if j < 406 then (if j = 397 then 0x803be4ea14fd178b8c6267dadffe2b4b15f else 0) else (if j = 406 then 0x8006e9ea06d0401d8cdbae261a0d7363563 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 324 orth unbiased (324 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 324 orth unbiased (324 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 324 orth unbiased (324 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 324 orth unbiased (324 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 324 orth unbiased (324 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 4 (fun d => checkPair 324 orth unbiased (324 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 324 pass both released edge tests. -/
theorem checked : Rows 324 325 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row324

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
