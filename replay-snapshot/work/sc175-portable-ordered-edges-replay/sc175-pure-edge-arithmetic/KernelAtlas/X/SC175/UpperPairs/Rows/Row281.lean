import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row281
private def orth (j : Nat) : Nat := (if j = 398 then 0xb2df2b221b7e562f0401ab21f8d57212b43 else 0)
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j < 375 then (if j = 368 then 0x803ffc44621273fb2e3ae29f55ef153e8f7 else 0) else (if j = 375 then 0x803ff44ec55b5f0d697261fa34996ac5931 else 0)) else (if j < 403 then (if j = 393 then 0x80001b31767936c4894c7a5d1845cc7668f else 0) else (if j < 407 then (if j = 403 then 0x80001547aabfda42c9b14b23378e63b458a else 0) else (if j = 407 then 0x803e30d2eb7e1dbffd0fc16535811d1f7ad else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 281 orth unbiased (281 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 15 (fun d => checkPair 281 orth unbiased (281 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 281 pass both released edge tests. -/
theorem checked : Rows 281 282 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
end Row281

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
