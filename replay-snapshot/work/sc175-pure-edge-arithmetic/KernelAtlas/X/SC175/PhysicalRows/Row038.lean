import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row038

private def orth (j : Nat) : Nat := (if j < 407 then (if j = 237 then 0x1c3294317dd679f6e8c58b4b5e7ba5005d9 else 0) else (if j = 407 then 0x5fdf16b2c8b75a0c380181a1eacb0b35949 else 0))
private def unbiased (j : Nat) : Nat := (if j < 401 then (if j < 397 then (if j = 375 then 0x803ff42874c9a75577896b19ed68fd4bf30 else 0) else (if j = 397 then 0x803980070645968fee81b55f565d1d3ab98 else 0)) else (if j < 406 then (if j = 401 then 0x8003e3c001c26999930a53d3a9ae359228f else 0) else (if j = 406 then 0x800017de4db887bb99796de97829be9858a else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 38 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 38 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 38 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 38 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 38 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 38 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 38 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 38 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 38 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 38 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 38 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 38 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 38 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 38 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 38 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 38 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 38 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 38 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 38 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 38 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 38 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 38 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 38 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 38 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 38 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 38 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 38. -/
theorem checked : Rows 38 39 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row038

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
