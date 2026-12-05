import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row083

private def orth (j : Nat) : Nat := (if j < 155 then (if j < 78 then (if j < 31 then (if j < 5 then (if j < 2 then (if j = 0 then 0x14f863e560ffcc44a7bb52cf5ee93734bfc else 0) else (if j = 2 then 0x6b00158bb134d405837936fa26c56043366 else 0)) else (if j < 25 then (if j = 5 then 0x5efa49e5b60075ddf4f6488c268f79cd1cb else 0) else (if j = 25 then 0x13f126fd6016fff44f744811d48fe936fdc else 0))) else (if j < 76 then (if j < 67 then (if j = 31 then 0x7e3d04fe44cf8cbe28eb6bcf8ffd48db8a5 else 0) else (if j = 67 then 0x6f80145f6b51921737495336659db43ef38 else 0)) else (if j < 77 then (if j = 76 then 0x777fc5ea7135fffcfc01478d47ef68e0d28 else 0) else (if j = 77 then 0x7cfffeed20e75704e8deec105ee9184ed3d else 0)))) else (if j < 136 then (if j < 99 then (if j < 84 then (if j = 78 then 0x793ff55229de486df9055bce1f8579e1ccf else 0) else (if j = 84 then 0x267d55d105f70ed387dd3192effd1254ba9 else 0)) else (if j < 128 then (if j = 99 then 0x75fff5c5b6d58cce6d1c6bc91f895ecdd49 else 0) else (if j = 128 then 0x2bb7f5c540f34fd48f6241d47cc164483ff else 0))) else (if j < 147 then (if j < 144 then (if j = 136 then 0x7dbff579e5e34d9ecca34bd07ffd2debcee else 0) else (if j = 144 then 0x7d7ff56d55e40dbf211e58071db167de9e2 else 0)) else (if j < 150 then (if j = 147 then 0x103583b17effc8a59fa6528a4e55a637bf9 else 0) else (if j = 150 then 0x1835f58d74397ff3df4e2b5736e39742b87 else 0))))) else (if j < 245 then (if j < 177 then (if j < 162 then (if j < 160 then (if j = 155 then 0x883ffea53adad2e4f546dd11ccacef5fdd6 else 0) else (if j = 160 then 0x73c0151f8d3094a7335439b654619946be9 else 0)) else (if j < 163 then (if j = 162 then 0x7ebf64d5d1dd0e6f24d76809effd14db143 else 0) else (if j = 163 then 0x29b437ad8832bad3c7243ed7e46762437ff else 0))) else (if j < 208 then (if j < 191 then (if j = 177 then 0x86bfffd121e8d443b916e48dee0cbc639c5 else 0) else (if j = 191 then 0x7dffff1981e54d454500f38e4c152d479fd else 0)) else (if j < 229 then (if j = 208 then 0x8b3ff5798ee2918eb0c547922de536f2546 else 0) else (if j = 229 then 0x28b7b5054deb50c413b452d22ffd074bf5d else 0)))) else (if j < 287 then (if j < 266 then (if j < 251 then (if j = 245 then 0x1138f6cd8421ff327bb13e4c44ffeb46bff else 0) else (if j = 251 then 0x29fcd5e8e0fa52b32bc93fd8be84d1417ff else 0)) else (if j < 279 then (if j = 266 then 0x8f8014b357371427f76249b9f3a963527a4 else 0) else (if j = 279 then 0x887ffed103da19d48923d491cf08d66dd42 else 0))) else (if j < 336 then (if j < 302 then (if j = 287 then 0x176f657d7535fff3bf6824d6e7a753413c0 else 0) else (if j = 302 then 0x1b76e3c58ff1cd04bbbb588b2ffd524777d else 0)) else (if j < 339 then (if j = 336 then 0xef035619323fff4078636d0075fa33fbad else 0) else (if j = 339 then 0x1878b4d541ffcb242fce380cbf75574a3f9 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 251 then (if j = 162 then 0x8000170a327de7a5e6218562c68e60751e9 else 0) else (if j < 333 then (if j = 251 then 0x800019414164ad88bdd68cd95722b89316c else 0) else (if j = 333 then 0x80001b95b1945448f598a39e8801df8a980 else 0))) else (if j < 393 then (if j = 385 then 0x800010e6bbb2062973867917f8965b891f8 else 0) else (if j < 394 then (if j = 393 then 0x803ffe15830c75774d9dca995a159fc4c0a else 0) else (if j = 394 then 0x800016f2c8726048898e6ee1379a7d8d19b else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 83 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 83 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 83 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 83 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 83 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 83 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 83 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 83 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 83 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 83 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 83 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 83 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 83 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 83 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 83 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 83 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 83 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 83 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 83 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 83 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 83 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 83 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 83 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 83 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 83 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 83 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 83. -/
theorem checked : Rows 83 84 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row083

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
