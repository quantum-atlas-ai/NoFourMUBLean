import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row253
private def orth (j : Nat) : Nat := (if j < 343 then (if j < 293 then (if j < 262 then (if j = 257 then 0xc9f5a55152ffd3941f1a4b926ca53d53bf9 else 0) else (if j = 262 then 0x847ff50177f2d14e9cc242912fb909f5918 else 0)) else (if j < 317 then (if j = 293 then 0x8a3ff4adf9e98bfda10f58ce9fe94ee90c8 else 0) else (if j = 317 then 0xe17614394fffcee4eb7b5a4caf912b4939b else 0))) else (if j < 363 then (if j < 362 then (if j = 343 then 0xf53b55f1c417fe84037936d016b7bb2f3ff else 0) else (if j = 362 then 0xe4f0476598063a957b6f610c74dfff367a7 else 0)) else (if j < 372 then (if j = 363 then 0x62c0156b5811d928037537fd4388f25fff9 else 0) else (if j = 372 then 0xcb3595c10cf85384ff2b4ad90c1121487ff else 0))))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 362 then (if j = 327 then 0x803fff0e1a2be32675a5cdd34aa5bbbd83a else 0) else (if j = 362 then 0x800016025186e7f7a5ad815eea69ae9c555 else 0)) else (if j < 379 then (if j = 365 then 0x803f6bb1bb036afad5e7c7d59b9968ce001 else 0) else (if j < 385 then (if j = 379 then 0x8000197eda30185a15fd8e25d9017a721e9 else 0) else (if j = 385 then 0x803f113a8effcd175a7d57a39ebce3abd27 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 253 orth unbiased (253 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 253 orth unbiased (253 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 253 orth unbiased (253 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 253 orth unbiased (253 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 253 orth unbiased (253 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 253 orth unbiased (253 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 253 orth unbiased (253 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 253 orth unbiased (253 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 253 orth unbiased (253 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 11 (fun d => checkPair 253 orth unbiased (253 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 253 pass both released edge tests. -/
theorem checked : Rows 253 254 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 11)] (by decide +kernel)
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
end Row253

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
