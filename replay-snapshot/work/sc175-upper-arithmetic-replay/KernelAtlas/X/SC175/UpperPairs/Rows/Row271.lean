import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row271
private def orth (j : Nat) : Nat := (if j < 302 then (if j < 290 then (if j = 287 then 0x8cc0ef74196d195cf186edd484bd53ffc7f else 0) else (if j = 290 then 0xcff606d45accd28cb26a4a4f1ddd0bffd66 else 0)) else (if j < 339 then (if j = 302 then 0x72fff2b3f26b0c953b9e5c7f20d9865538d else 0) else (if j < 348 then (if j = 339 then 0x75fff41ff1584a94b3d2433be15d7a687c5 else 0) else (if j = 348 then 0x7e3ff5b7f331bcd4090b367a74d3ed53911 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 365 then (if j = 327 then 0x803ffc6e096cac21f9ea40e30c09fd90d8a else 0) else (if j = 365 then 0x803ff7622509acc5a7a85167ac3dc57b181 else 0)) else (if j < 390 then (if j = 379 then 0x803a2787ff41dbc8d92897b6b37a9f49994 else 0) else (if j < 393 then (if j = 390 then 0x80001992e79f1b8610fe93b054daa0401d7 else 0) else (if j = 393 then 0x80001b0a3f57ae93d1c592e5a5c66f59a15 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 271 orth unbiased (271 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 271 orth unbiased (271 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 271 orth unbiased (271 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 271 orth unbiased (271 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 271 orth unbiased (271 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 271 orth unbiased (271 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 271 orth unbiased (271 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 271 orth unbiased (271 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 9 (fun d => checkPair 271 orth unbiased (271 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 271 pass both released edge tests. -/
theorem checked : Rows 271 272 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 9)] (by decide +kernel)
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
end Row271

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
