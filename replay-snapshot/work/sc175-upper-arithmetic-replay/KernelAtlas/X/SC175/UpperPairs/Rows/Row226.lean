import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row226
private def orth (j : Nat) : Nat := (if j = 403 then 0x5319d7c7c2ae1690062bdd6b46b1d34dd21 else 0)
private def unbiased (j : Nat) : Nat := (if j < 400 then (if j < 391 then (if j = 383 then 0x80001594d84de2aeb6b4668bb59e36df293 else 0) else (if j = 391 then 0x803e8cfa7f4b7ff25c80cc08f346f98b64a else 0)) else (if j < 405 then (if j = 400 then 0x803f0a866575bad5d801dcc5e2bae988e76 else 0) else (if j < 407 then (if j = 405 then 0x8003283422611f5967ff9acbe35aacabaa6 else 0) else (if j = 407 then 0x80082776abb3dc5b8c0179d9c785c78aea9 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 226 orth unbiased (226 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 226 orth unbiased (226 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 226 orth unbiased (226 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 226 orth unbiased (226 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 226 orth unbiased (226 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 226 orth unbiased (226 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 226 orth unbiased (226 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 226 orth unbiased (226 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 226 orth unbiased (226 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 226 orth unbiased (226 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 226 orth unbiased (226 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 6 (fun d => checkPair 226 orth unbiased (226 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 226 pass both released edge tests. -/
theorem checked : Rows 226 227 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row226

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
