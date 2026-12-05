import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row152

private def orth (j : Nat) : Nat := (if j < 140 then (if j < 37 then (if j < 15 then (if j < 8 then (if j = 3 then 0xfe79247fab5edc0087da267ff420b36e7f4 else 0) else (if j < 10 then (if j = 8 then 0x79fff35535f4107fa935615a9e8cf6f5464 else 0) else (if j = 10 then 0xcbb264cf1656131ffd2f4ebf84b943c853c else 0))) else (if j < 28 then (if j < 20 then (if j = 15 then 0x848016eb5660fa20a1a3537e724fb453937 else 0) else (if j = 20 then 0x847f1e19094456dffcf4fc16a418dde293b else 0)) else (if j < 34 then (if j = 28 then 0xf2b2f5976d6c19603fd81dfff4ed0855bf1 else 0) else (if j = 34 then 0xd7f205f7103f571ffd06477ca5dccad0997 else 0)))) else (if j < 89 then (if j < 52 then (if j < 39 then (if j = 37 then 0xd73215b72d5492cffcea493de4c109d297b else 0) else (if j = 39 then 0x847fef34c83e561fcd1ef9d474e0c5ffcd7 else 0)) else (if j < 87 then (if j = 52 then 0xe23934b75a8bd8c1736134bdb5bcd1453ff else 0) else (if j = 87 then 0x7940171f7057349195bf577a23cfa6638db else 0))) else (if j < 106 then (if j < 101 then (if j = 89 then 0x7effc42d05e7109ffd4c4256bfd50de7cea else 0) else (if j = 101 then 0x8bbffecd443854dff0dfe99b75d436ee53f else 0)) else (if j < 121 then (if j = 106 then 0x827fc390ddf64f7ffd704d569f88e7fd8a3 else 0) else (if j = 121 then 0xd8b525236658907ffcea47fb24f138ec10b else 0))))) else (if j < 320 then (if j < 227 then (if j < 198 then (if j < 153 then (if j = 140 then 0x8d3ffdcd4742185f7cdbe754a5a4a3e9967 else 0) else (if j = 153 then 0x7d7ff4995eee0d6ffcee5061cddd5be3443 else 0)) else (if j < 207 then (if j = 198 then 0x863ff5293dee14af949341a25ee100d74c0 else 0) else (if j = 207 then 0xea3513bf7c6b59d1f7ce313ff331516cf6e else 0))) else (if j < 285 then (if j < 242 then (if j = 227 then 0x8ebffe0d3b4fd06f8d1ae65c74aca2e6939 else 0) else (if j = 242 then 0x917ffecd2b315c5fbca8ec12e62c5bfd946 else 0)) else (if j < 300 then (if j = 285 then 0xca75d44f2857935ffd33593cb49514da530 else 0) else (if j = 300 then 0xd8f465175641959ffd06447a962902ef4fc else 0)))) else (if j < 360 then (if j < 343 then (if j < 334 then (if j = 320 then 0xc3f744630a5d929ffd41547c54d578d18f7 else 0) else (if j = 334 then 0x7effa3ed06e750ff5d7c55d20f04f7ffcd3 else 0)) else (if j < 347 then (if j = 343 then 0x8fc017c34f44f6c281a343bec39f4f57175 else 0) else (if j = 347 then 0x7b7ff4453adfcedf696f57962e4d43efcaa else 0))) else (if j < 378 then (if j < 376 then (if j = 360 then 0x80fff4294ef5d13fbcce55650e2d07e1c41 else 0) else (if j = 376 then 0xdf3444cf954f533ffcca4c3c94bcd6eed47 else 0)) else (if j < 399 then (if j = 378 then 0x857ff54142db929f78f9425cce6142da4e7 else 0) else (if j = 399 then 0xd0f375730f4c93fffd25443e458d4ccad32 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 378 then (if j = 365 then 0x800017ed803febea22409cd557be42a756b else 0) else (if j = 378 then 0x80001a824d6da444c5e7921d36d1fb85223 else 0)) else (if j < 393 then (if j = 391 then 0x800019bac80569a91dd493e475f15193e4e else 0) else (if j = 393 then 0x803ffd39378d72c4ecdf726656e4c195b03 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 152 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 152 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 152 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 152 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 152 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 152 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 152 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 152 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 152 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 152 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 152 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 152 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 152 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 152 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 152 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 152 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 152 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 152 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 152 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 152 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 152 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 152 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 152 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 152 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 152 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 152 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 152. -/
theorem checked : Rows 152 153 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row152

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
