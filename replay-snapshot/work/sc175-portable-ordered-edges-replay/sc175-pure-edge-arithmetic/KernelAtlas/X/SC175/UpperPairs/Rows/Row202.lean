import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row202
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 400 then (if j < 391 then (if j = 357 then 0x8000118d879a798a3d8736d53a17b098d3a else 0) else (if j < 392 then (if j = 391 then 0x803ffdb18f173f05ad4fcfd8c5cf3b4c955 else 0) else (if j = 392 then 0x803a1de886261c7d3a53505136a21effde7 else 0))) else (if j < 406 then (if j < 405 then (if j = 400 then 0x803ffb6d8846b9b84cd4db1685fb5c4513e else 0) else (if j = 405 then 0x8001b800b9a3d60567ff8596569ecd84600 else 0)) else (if j < 407 then (if j = 406 then 0x8030d76598b8801cf27060d9081ad9b3d3f else 0) else (if j = 407 then 0x800016be7ba3230c281073d517c62395e75 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 202 orth unbiased (202 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 14 (fun d => checkPair 202 orth unbiased (202 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 202 pass both released edge tests. -/
theorem checked : Rows 202 203 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 14)] (by decide +kernel)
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
end Row202

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
