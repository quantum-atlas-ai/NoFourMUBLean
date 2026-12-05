import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row310
private def orth (j : Nat) : Nat := (if j = 407 then 0x5664171f00aa1b1b7c0184187a3b9a2d58d else 0)
private def unbiased (j : Nat) : Nat := (if j < 348 then (if j < 327 then (if j < 324 then (if j = 315 then 0x80001b2969439948d6f77550063673ad277 else 0) else (if j = 324 then 0x803fffa6047a2f80950eba0873db8f7aa23 else 0)) else (if j < 345 then (if j = 327 then 0x80346d41de75a55006a63d94c7422bb9adc else 0) else (if j = 345 then 0x803ffa3653e9c6b092ea23c4cc9a758cb59 else 0))) else (if j < 401 then (if j < 368 then (if j = 348 then 0x8000183e09402e2841f695d936d27a78607 else 0) else (if j = 368 then 0x803d169ae326515ffdca40f5c6fd9ac8127 else 0)) else (if j < 406 then (if j = 401 then 0x8007f20401b96d0b42f837cc2a0ea1aae90 else 0) else (if j = 406 then 0x8000171a66b6cceb016c6467488de99a586 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 310 orth unbiased (310 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 2 (fun d => checkPair 310 orth unbiased (310 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 310 pass both released edge tests. -/
theorem checked : Rows 310 311 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
end Row310

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
