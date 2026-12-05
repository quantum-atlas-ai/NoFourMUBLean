import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row152
private def orth (j : Nat) : Nat := (if j < 320 then (if j < 227 then (if j < 198 then (if j = 153 then 0x7d7ff4995eee0d6ffcee5061cddd5be3443 else 0) else (if j < 207 then (if j = 198 then 0x863ff5293dee14af949341a25ee100d74c0 else 0) else (if j = 207 then 0xea3513bf7c6b59d1f7ce313ff331516cf6e else 0))) else (if j < 285 then (if j < 242 then (if j = 227 then 0x8ebffe0d3b4fd06f8d1ae65c74aca2e6939 else 0) else (if j = 242 then 0x917ffecd2b315c5fbca8ec12e62c5bfd946 else 0)) else (if j < 300 then (if j = 285 then 0xca75d44f2857935ffd33593cb49514da530 else 0) else (if j = 300 then 0xd8f465175641959ffd06447a962902ef4fc else 0)))) else (if j < 360 then (if j < 343 then (if j < 334 then (if j = 320 then 0xc3f744630a5d929ffd41547c54d578d18f7 else 0) else (if j = 334 then 0x7effa3ed06e750ff5d7c55d20f04f7ffcd3 else 0)) else (if j < 347 then (if j = 343 then 0x8fc017c34f44f6c281a343bec39f4f57175 else 0) else (if j = 347 then 0x7b7ff4453adfcedf696f57962e4d43efcaa else 0))) else (if j < 378 then (if j < 376 then (if j = 360 then 0x80fff4294ef5d13fbcce55650e2d07e1c41 else 0) else (if j = 376 then 0xdf3444cf954f533ffcca4c3c94bcd6eed47 else 0)) else (if j < 399 then (if j = 378 then 0x857ff54142db929f78f9425cce6142da4e7 else 0) else (if j = 399 then 0xd0f375730f4c93fffd25443e458d4ccad32 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 378 then (if j = 365 then 0x800017ed803febea22409cd557be42a756b else 0) else (if j = 378 then 0x80001a824d6da444c5e7921d36d1fb85223 else 0)) else (if j < 393 then (if j = 391 then 0x800019bac80569a91dd493e475f15193e4e else 0) else (if j = 393 then 0x803ffd39378d72c4ecdf726656e4c195b03 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 152 orth unbiased (152 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 152 pass both released edge tests. -/
theorem checked : Rows 152 153 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row152

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
