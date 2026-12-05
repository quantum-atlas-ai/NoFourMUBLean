import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row279
private def orth (j : Nat) : Nat := (if j < 304 then (if j < 292 then (if j = 288 then 0x6740151f6b3339776d10543395b7c420dc3 else 0) else (if j = 292 then 0x83001427664c79e65d2b607ab51b523c14c else 0)) else (if j < 322 then (if j = 304 then 0x6351f1192113ff63cd7f60755bbe72c9ac else 0) else (if j = 322 then 0x7c80132b90427ae77114507a946fc737558 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 373 then (if j = 330 then 0x800016f62c9a5686ca94646139aa2355a78 else 0) else (if j = 373 then 0x800016b2cc53dd0922216be1f7c9ca79a90 else 0)) else (if j < 397 then (if j = 385 then 0x8000150a9b80526876e0785c0696258c263 else 0) else (if j < 403 then (if j = 397 then 0x803ff38b58511f1cbd62b45e5b91ff1e9ec else 0) else (if j = 403 then 0x80001797019c5bf2de3461a678be1e63a38 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 279 orth unbiased (279 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 279 orth unbiased (279 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 279 orth unbiased (279 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 279 orth unbiased (279 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 279 orth unbiased (279 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 279 orth unbiased (279 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 279 orth unbiased (279 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 279 orth unbiased (279 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 1 (fun d => checkPair 279 orth unbiased (279 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 279 pass both released edge tests. -/
theorem checked : Rows 279 280 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
end Row279

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
