import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row259
private def orth (j : Nat) : Nat := (if j < 325 then (if j < 299 then (if j < 289 then (if j = 287 then 0x81001f750e3c78b51d52f253b5bba7438da else 0) else (if j = 289 then 0x21b7cf98f0500daea568dd93237dc8ffcb2 else 0)) else (if j < 302 then (if j = 299 then 0x1571af656d3c0e7ec931ea51e4d132ffcd4 else 0) else (if j = 302 then 0x72c01f1517f2cd54fd44e690af4d98484ce else 0))) else (if j < 336 then (if j < 333 then (if j = 325 then 0x1dbd4ffcdd4c52ee8126dace23e9ecf50f8 else 0) else (if j = 333 then 0x6b026ea8ef507d046d3bffd32523664f8e3 else 0)) else (if j < 339 then (if j = 336 then 0x84011ffd383335f55149d991f54ffc42923 else 0) else (if j < 384 then (if j = 339 then 0x6ec01f9ccffd4de3ed7df990ceb1ae58452 else 0) else (if j = 384 then 0xac8014392d8776b3bb4f495bf3bfc04c73c else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j = 393 then 0x803ffc75037aff31959ea492fab2393029a else 0) else (if j = 403 then 0x800019438d93d9e0d2035b1f689e869a588 else 0))

private theorem window0 : allNat 16 (fun d => checkPair 259 orth unbiased (259 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 259 orth unbiased (259 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 259 orth unbiased (259 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 259 orth unbiased (259 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 259 orth unbiased (259 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 259 orth unbiased (259 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 259 orth unbiased (259 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 259 orth unbiased (259 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 259 orth unbiased (259 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 5 (fun d => checkPair 259 orth unbiased (259 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 259 pass both released edge tests. -/
theorem checked : Rows 259 260 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
end Row259

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
