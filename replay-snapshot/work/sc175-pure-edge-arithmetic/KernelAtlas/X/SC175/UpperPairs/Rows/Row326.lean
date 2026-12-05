import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row326
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 396 then (if j < 342 then (if j < 332 then (if j = 331 then 0x803ff392f578dc6f44ae84775308bfba210 else 0) else (if j = 332 then 0x803ff4247ce3e2b5f7458f661c40702973d else 0)) else (if j < 393 then (if j = 342 then 0x803ff10332b2a6ccd82294f9f1fc42c4a3b else 0) else (if j = 393 then 0x80379b8026aa7ff50d0f92f03c109f545bd else 0))) else (if j < 403 then (if j < 402 then (if j = 396 then 0x80001b4e2f9e97a7a121ae66e7cd205ae5a else 0) else (if j = 402 then 0x803ff0fb899052bf250485f352c4d9c5e13 else 0)) else (if j < 407 then (if j = 403 then 0x80363553ff9e18111e6cbdf295d18055997 else 0) else (if j = 407 then 0x800019febb891ad9b08997a2f8e58a67214 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 326 orth unbiased (326 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 326 orth unbiased (326 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 326 orth unbiased (326 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 326 orth unbiased (326 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 326 orth unbiased (326 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 2 (fun d => checkPair 326 orth unbiased (326 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 326 pass both released edge tests. -/
theorem checked : Rows 326 327 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row326

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
