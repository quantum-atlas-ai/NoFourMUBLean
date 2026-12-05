import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row197
private def orth (j : Nat) : Nat := (if j < 290 then (if j < 235 then (if j < 210 then (if j = 204 then 0x85ffa620eaffce3d1d6458582d9510f6ccd else 0) else (if j < 231 then (if j = 210 then 0xb6ec54f7d2998d3fbff33f1c4a115883b9 else 0) else (if j = 231 then 0x867bd568c8ffd06d45885a558db8fff94ed else 0))) else (if j < 287 then (if j < 245 then (if j = 235 then 0x837af6d54effd4cc2ca763e94c5d10bc4c4 else 0) else (if j = 245 then 0x7780c86f833b78d239593ffff4d3753b56c else 0)) else (if j < 289 then (if j = 287 then 0x80c019177c1cf15541683d7c170f15329a8 else 0) else (if j = 289 then 0x2ab4c5e7bf44130d712b4e3235b8faffd3e else 0)))) else (if j < 344 then (if j < 325 then (if j < 299 then (if j = 290 then 0x1ab24423654695d477ff39f98399916e352 else 0) else (if j = 299 then 0x20f2762fc22b193d9d0c45b3d678b2ffd5e else 0)) else (if j < 336 then (if j = 325 then 0x133b157fe22e90ffe8fc4abff44470fa96c else 0) else (if j = 336 then 0x8f0049a38321f4e37d60493ff6036122175 else 0))) else (if j < 371 then (if j < 358 then (if j = 344 then 0xc3523fba245d76353ff39fcb42d085f3be else 0) else (if j = 358 then 0x7e7edd94c24524fd3d27d388d7192fffd30 else 0)) else (if j < 384 then (if j = 371 then 0x2b7696135a40538ef92c4b3ff4a935c8d53 else 0) else (if j = 384 then 0x7b7c66f10affd4cd00b14aa60d590cc5cfd else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 375 then (if j = 333 then 0x80001bad09a314e80e2e9158e9818183a3f else 0) else (if j = 375 then 0x80001705bd7169e7ee2480209825be6c67e else 0)) else (if j < 394 then (if j = 392 then 0x80397c40014968c767665466586e881b33a else 0) else (if j < 398 then (if j = 394 then 0x8000173f0b99973619c65f2a9931d057263 else 0) else (if j = 398 then 0x803bd85a058b71da6801a61b98d53286a2d else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 197 orth unbiased (197 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 3 (fun d => checkPair 197 orth unbiased (197 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 197 pass both released edge tests. -/
theorem checked : Rows 197 198 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 3)] (by decide +kernel)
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
end Row197

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
