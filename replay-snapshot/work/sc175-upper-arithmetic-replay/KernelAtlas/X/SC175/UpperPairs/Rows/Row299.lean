import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row299
private def orth (j : Nat) : Nat := (if j < 364 then (if j < 330 then (if j = 304 then 0x8a3db70351463b4209a0417ff36b6060d3f else 0) else (if j = 330 then 0xdef40527725c8bbffd18477e03f984e20f8 else 0)) else (if j < 374 then (if j = 364 then 0xd9b4a467705c8eeffd19503e839d29e4d35 else 0) else (if j = 374 then 0xf7ac0f38e846937ff8fbffd8e3ecdbed4e8 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 395 then (if j < 377 then (if j < 354 then (if j = 327 then 0x803bbffdd875e1d33169ecdc2471f56edbf else 0) else (if j < 375 then (if j = 354 then 0x803ff8d9926927171260b7db338ecae243a else 0) else (if j = 375 then 0x800015962a872798fd9d6321e8c67099152 else 0))) else (if j < 381 then (if j = 377 then 0x803ff8c61081db18b9d9705d36c6f9ac511 else 0) else (if j < 393 then (if j = 381 then 0x8000195dda7d201965809f52d7ea4cac55f else 0) else (if j = 393 then 0x80001addd77d37347cec86e2aa89af76591 else 0)))) else (if j < 402 then (if j < 396 then (if j = 395 then 0x800016a5209228e6deaa819477f6c7919a8 else 0) else (if j < 400 then (if j = 396 then 0x803ff8f579e0d848f107739fd499cf986df else 0) else (if j = 400 then 0x803ff157feb91ec830d1a373720f54678c7 else 0))) else (if j < 405 then (if j = 402 then 0x803e24c1e069449fff02b112c62e98d449c else 0) else (if j < 407 then (if j = 405 then 0x803ff42df48fac836b22b699352da1c5d8f else 0) else (if j = 407 then 0x803ff86dffd9a0e9801276df84c1bc8b714 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 299 orth unbiased (299 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 13 (fun d => checkPair 299 orth unbiased (299 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 299 pass both released edge tests. -/
theorem checked : Rows 299 300 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 13)] (by decide +kernel)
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
end Row299

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
