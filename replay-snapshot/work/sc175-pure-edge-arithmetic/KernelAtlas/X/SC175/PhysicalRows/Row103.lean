import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row103

private def orth (j : Nat) : Nat := (if j < 106 then (if j < 37 then (if j < 15 then (if j < 8 then (if j = 3 then 0xefb39327e7351075d7ff5337a16d547a7a2 else 0) else (if j < 10 then (if j = 8 then 0x797ff60cb8f7d19c85ac6e56fd30e9ee0ec else 0) else (if j = 10 then 0xd778440bff3f925ded604a7e43b936e6934 else 0))) else (if j < 28 then (if j < 20 then (if j = 15 then 0xa38194b7bb41fff4ace524bd73f3aa5a188 else 0) else (if j = 20 then 0x6ebffe7883615ccd3d40f293449156de50e else 0)) else (if j < 34 then (if j = 28 then 0xef705433c6498ce4efff3f7b12758c5bbbb else 0) else (if j = 34 then 0xe13585dbff28585ccd3243f78580d2ea59e else 0)))) else (if j < 64 then (if j < 39 then (if j = 37 then 0xdeb5b5bbff4213acb52447f9141110ed189 else 0) else (if j < 52 then (if j = 39 then 0x6e7fffd4305fda3d755cec5125413afecba else 0) else (if j = 52 then 0xeaf912cffa594d14d7e7523b22c95240fff else 0))) else (if j < 89 then (if j < 87 then (if j = 64 then 0x3901aa28b3fef480057f3be28df38731d1f else 0) else (if j = 87 then 0x98c0146be0303d65312421f9d56bad6a12c else 0)) else (if j < 101 then (if j = 89 then 0x7ffff62877ea932d15de4891cf1108e7559 else 0) else (if j = 101 then 0x763ffed8e2631a9c6d18d0d966e0ebde90a else 0))))) else (if j < 285 then (if j < 173 then (if j < 121 then (if j = 106 then 0x81bf75d442ffd0eda5d452925e94e5fe50d else 0) else (if j < 138 then (if j = 121 then 0xcf35c527ff52d27bd1514c7184d956fc53b else 0) else (if j = 138 then 0x87c025d7b437fc74491e36fff4c3a23e55c else 0))) else (if j < 207 then (if j < 198 then (if j = 173 then 0xa540152bc42bbdc604e714b8861b8b5b9a7 else 0) else (if j = 198 then 0x89bff71c95f1d7dca9364addce28eece14a else 0)) else (if j < 242 then (if j = 207 then 0xe772f2c7e04fcb65ebff523c30a9a76db6e else 0) else (if j = 242 then 0x7dbffec0d25b21bc98d2d1106724eff6d22 else 0)))) else (if j < 356 then (if j < 320 then (if j < 300 then (if j = 285 then 0xcc391433ff4453ccd5735db6b3d91bf1948 else 0) else (if j = 300 then 0xd17554c3ff39970c755e4531d6252afd526 else 0)) else (if j < 343 then (if j = 320 then 0xc43c03dbff5311cc898055f6744179ee8ff else 0) else (if j = 343 then 0xad40b593d528ffe548d510bff51f85541a3 else 0))) else (if j < 376 then (if j < 362 then (if j = 356 then 0xdd78c2a3c863903513bb57fff2598242382 else 0) else (if j = 362 then 0x7bc01647d63a3e7378ed3f3b545bfe41936 else 0)) else (if j < 399 then (if j = 376 then 0xcfb2a547ea49970bfd3156ef74e506ffd70 else 0) else (if j = 399 then 0xda3904b3ff3dd3ad51503d39252d3bf5120 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j = 391 then 0x800018feaf0dad4901c894a42655b87524b else 0) else (if j < 399 then (if j = 393 then 0x803ffc1cc19532e6f8f975f305d1675aeb3 else 0) else (if j = 399 then 0x80001a0db67021263e658bdf9852324fe52 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 103 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 103 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 103 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 103 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 103 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 103 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 103 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 103 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 103 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 103 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 103 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 103 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 103 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 103 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 103 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 103 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 103 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 103 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 103 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 103 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 103 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 103 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 103 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 103 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 103 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 103 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 103. -/
theorem checked : Rows 103 104 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row103

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
