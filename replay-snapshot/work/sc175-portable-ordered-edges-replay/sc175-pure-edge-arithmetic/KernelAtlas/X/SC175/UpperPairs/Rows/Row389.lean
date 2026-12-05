import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row389
private def orth (j : Nat) : Nat := (if j = 398 then 0xc82f99b1d99c577e8034b75528bdaa007f7 else 0)
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j < 392 then (if j = 390 then 0x800017cd9f9a247861a787158801c97a6da else 0) else (if j = 392 then 0x80001a490d2da69966ea816bc635a667a6e else 0)) else (if j < 396 then (if j = 394 then 0x8000185e618c214685a39d9ea7e64d669c0 else 0) else (if j < 407 then (if j = 396 then 0x803e24d2a86453184353ae53052583533ff else 0) else (if j = 407 then 0x803ff2a27c5d5b7a6717b2d8863963377de else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 389 orth unbiased (389 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 3 (fun d => checkPair 389 orth unbiased (389 + (16 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 389 pass both released edge tests. -/
theorem checked : Rows 389 390 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact window0
  · exact window16
end Row389

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
