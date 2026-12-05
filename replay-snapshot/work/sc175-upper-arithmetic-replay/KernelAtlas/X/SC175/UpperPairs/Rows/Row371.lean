import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row371
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 395 then (if j < 387 then (if j < 377 then (if j = 375 then 0x80001541f07d268a91c152e85a3a2d649e3 else 0) else (if j = 377 then 0x803ffb75a069dc89bda654ed77cab43b244 else 0)) else (if j < 389 then (if j = 387 then 0x803ff8a8ce72e6fb26055e33a84e6e2c61c else 0) else (if j = 389 then 0x80001a8e4129503a7ed59f6944d12b82289 else 0))) else (if j < 397 then (if j < 396 then (if j = 395 then 0x8000161e058d6356ae5f60a789521e45e7d else 0) else (if j = 396 then 0x803ff980f7cd1b19e14c6cb2561d7f4daed else 0)) else (if j < 400 then (if j = 397 then 0x80183376c298d66ffc98576c49c96e562a9 else 0) else (if j < 407 then (if j = 400 then 0x803ff27b75b85dd72567b13702a6a02e9c9 else 0) else (if j = 407 then 0x803ff97128d1a2fa1482736e85f17e57af3 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 371 orth unbiased (371 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 371 orth unbiased (371 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 5 (fun d => checkPair 371 orth unbiased (371 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 371 pass both released edge tests. -/
theorem checked : Rows 371 372 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row371

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
