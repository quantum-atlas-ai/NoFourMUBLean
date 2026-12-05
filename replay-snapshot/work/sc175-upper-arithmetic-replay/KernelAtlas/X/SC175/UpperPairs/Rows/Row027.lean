import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row027
private def orth (j : Nat) : Nat := (if j < 141 then (if j = 57 then 0xc34563ece88832de3d435fab2433b9c2c01 else 0) else (if j < 407 then (if j = 141 then 0x93fff3378ecd61f47d330cb1ff81049e551 else 0) else (if j = 407 then 0x5fde775eacb15bebe401841f2abb1333570 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 327 then (if j < 199 then (if j = 48 then 0x8000155ea56cdc683a7d42e57b06787fd66 else 0) else (if j < 315 then (if j = 199 then 0x8000195acb97dd442da067233b26b56611b else 0) else (if j = 315 then 0x80001abd7c5999f7e2d75a1bea5ac37a996 else 0))) else (if j < 385 then (if j < 368 then (if j = 327 then 0x8031fdede87464c00680349607467eabed1 else 0) else (if j = 368 then 0x803d9852bd144c7ffe18223569a64ab449e else 0)) else (if j < 401 then (if j = 385 then 0x803a656f9a51801c66ab3c2e685a33c54cb else 0) else (if j = 401 then 0x8009632001b8acca82e84190597e7ea4288 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 27 orth unbiased (27 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 13 (fun d => checkPair 27 orth unbiased (27 + (368 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 27 pass both released edge tests. -/
theorem checked : Rows 27 28 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window336
  · exact window352
  · exact window368
end Row027

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
