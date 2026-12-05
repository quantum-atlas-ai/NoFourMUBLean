import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row188
private def orth (j : Nat) : Nat := (if j = 232 then 0x6bbdf3f9fed5b7e4b1049a0e7f773a00599 else 0)
private def unbiased (j : Nat) : Nat := (if j < 405 then (if j < 391 then (if j = 223 then 0x80001b5f718cce3391be9038eb619025935 else 0) else (if j < 393 then (if j = 391 then 0x803d7cf515007bf7f9f0cc2088d30b288e7 else 0) else (if j = 393 then 0x803bf9189ed02f88f4a76fdfdffe1741529 else 0))) else (if j < 406 then (if j = 405 then 0x80001721d3b7d503d7427ae2e92673629a0 else 0) else (if j < 407 then (if j = 406 then 0x803177419eb5001c5ea75cd9a912b6b352d else 0) else (if j = 407 then 0x8000196b35bd4e18c8699fe148e90d546d5 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 188 orth unbiased (188 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 12 (fun d => checkPair 188 orth unbiased (188 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 188 pass both released edge tests. -/
theorem checked : Rows 188 189 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window208
end Row188

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
