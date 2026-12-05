import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row321
private def orth (j : Nat) : Nat := (if j < 388 then (if j = 384 then 0x793ffde8ecdb0d448e36fb964e048a62119 else 0) else (if j = 388 then 0x116f51dbff57b575d5624dbbe2a7ee4d142 else 0))
private def unbiased (j : Nat) : Nat := (if j < 390 then (if j < 365 then (if j < 344 then (if j = 327 then 0x803ffcf5f0c1db43c128705c9456468a6f1 else 0) else (if j = 344 then 0x800017c656679c09bdeb8ea6c78150a359c else 0)) else (if j < 366 then (if j = 365 then 0x803ff971c87166049a91731e250dda8e2fd else 0) else (if j = 366 then 0x8000175e67571db8467b72e476099b98271 else 0))) else (if j < 402 then (if j < 394 then (if j = 390 then 0x8000198251a4d6f8c51c9264e859429b9a4 else 0) else (if j = 394 then 0x803ff7afa0808696f24d1db5b561fc80ad8 else 0)) else (if j < 407 then (if j = 402 then 0x803ffcd1dd6b4608a6b9e5695490f8baccf else 0) else (if j = 407 then 0x803cc59a728858bffc7c54e09401e9f05f9 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 321 orth unbiased (321 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 321 orth unbiased (321 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 321 orth unbiased (321 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 321 orth unbiased (321 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 321 orth unbiased (321 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 7 (fun d => checkPair 321 orth unbiased (321 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 321 pass both released edge tests. -/
theorem checked : Rows 321 322 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row321

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
