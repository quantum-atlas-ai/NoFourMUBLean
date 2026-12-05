import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row076
private def orth (j : Nat) : Nat := (if j < 180 then (if j < 84 then (if j = 83 then 0x88ffc478d47ef68e0d285ea7135fffcfc01 else 0) else (if j = 84 then 0xbd0a1e0b3b7a9003e161d4b824f66b60c01 else 0)) else (if j < 259 then (if j = 180 then 0x76fb04b10977704ddd735f64559ba5cc801 else 0) else (if j = 259 then 0x263247d3aac2d724e4ac00763e0cf8921d9 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 375 then (if j < 324 then (if j = 298 then 0x80001626a8dda5d42cf050a71d8a7d614e8 else 0) else (if j < 342 then (if j = 324 then 0x803ff9abcd298b89bdfb163398e64fdb47a else 0) else (if j = 342 then 0x800014f263f9692554945125ce8e7f5d4c9 else 0))) else (if j < 385 then (if j = 375 then 0x803ffcd42d42bd261a3cd1e106ef523a8b2 else 0) else (if j < 392 then (if j = 385 then 0x803e52c27cd7c075bbff4ad1ccf1876e33e else 0) else (if j = 392 then 0x80001bcd9358dea3d73870231771e8979ed else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 76 orth unbiased (76 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 12 (fun d => checkPair 76 orth unbiased (76 + (320 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 76 pass both released edge tests. -/
theorem checked : Rows 76 77 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window224
  · exact window240
  · exact window256
  · exact window272
  · exact window288
  · exact window304
  · exact window320
end Row076

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
