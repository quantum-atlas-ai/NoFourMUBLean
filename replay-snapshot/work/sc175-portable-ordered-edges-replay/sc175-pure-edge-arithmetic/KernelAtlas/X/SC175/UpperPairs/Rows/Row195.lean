import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row195
private def orth (j : Nat) : Nat := (if j < 261 then (if j = 204 then 0xa2fb6de7995e4e934dbaedfa8005d58a0a4 else 0) else (if j < 407 then (if j = 261 then 0xa5c013290452b45e46129aa0019355ef021 else 0) else (if j = 407 then 0x53e1f722d4ae1c6b94018d1d0a1b6735d38 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 327 then (if j = 233 then 0x800014f0b452295f0e6f5f8cf59286dba5b else 0) else (if j < 368 then (if j = 327 then 0x8031cd29cc71e60006c24795667a30ae306 else 0) else (if j = 368 then 0x803de5a2b839146ffdb86134855179c7d48 else 0))) else (if j < 401 then (if j = 385 then 0x803ec137ff79c60c9648676f85117fd8148 else 0) else (if j < 406 then (if j = 401 then 0x8007c2fc01ba2bfacae846913986739ee85 else 0) else (if j = 406 then 0x800017a25ab507dbb97e6f299815c79b173 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 195 orth unbiased (195 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 5 (fun d => checkPair 195 orth unbiased (195 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 195 pass both released edge tests. -/
theorem checked : Rows 195 196 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 5)] (by decide +kernel)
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
end Row195

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
