import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row013
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 382 then (if j < 305 then (if j = 233 then 0x800015a1976926bb960d6feb6a8e0967942 else 0) else (if j < 326 then (if j = 305 then 0x80015ab7ff94d601953c9d3dfa1d4925d47 else 0) else (if j = 326 then 0x80001e86b15a4a15564ecbed17a8e34e9f9 else 0))) else (if j < 393 then (if j < 392 then (if j = 382 then 0x803ffbb4f2317ec5c1ffd62288c7102dc88 else 0) else (if j = 392 then 0x80001afd3865a2e63eb578a9f74dc28d5b4 else 0)) else (if j < 405 then (if j = 393 then 0x8002de061469ac9005fb8f67cb55334422f else 0) else (if j = 405 then 0x803ff419fe41e897cf7a52e6bd5b502211d else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 13 orth unbiased (13 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 11 (fun d => checkPair 13 orth unbiased (13 + (384 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 13 pass both released edge tests. -/
theorem checked : Rows 13 14 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window384
end Row013

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
