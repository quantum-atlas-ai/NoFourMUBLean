import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row213
private def orth (j : Nat) : Nat := (if j < 275 then (if j = 245 then 0xc6f2b6af7bc01bc4f0e10075de41089b19e else 0) else (if j = 275 then 0xcfb236acbf46daccf394005b59a8c8eaf6d else 0))
private def unbiased (j : Nat) : Nat := (if j < 401 then (if j = 389 then 0x803ffab2ec08c68d2295137598e600d18dc else 0) else (if j < 403 then (if j = 401 then 0x800015c893aba408070c5f5a9a1a077ea52 else 0) else (if j = 403 then 0x8000193f68911b9209ca552237b64b9fdd3 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 213 orth unbiased (213 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 3 (fun d => checkPair 213 orth unbiased (213 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 213 pass both released edge tests. -/
theorem checked : Rows 213 214 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window160
  · exact window176
  · exact window192
end Row213

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
