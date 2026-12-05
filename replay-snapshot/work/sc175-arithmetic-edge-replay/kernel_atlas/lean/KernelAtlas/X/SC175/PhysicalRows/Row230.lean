import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row230

private def orth (j : Nat) : Nat := (if j < 178 then (if j < 100 then (if j < 46 then (if j < 7 then (if j < 6 then (if j = 4 then 0x98c274b944ffcf24df664e0f3d994d493ff else 0) else (if j = 6 then 0x7d801f5143f29443e8e0f60aeeb4e5525a0 else 0)) else (if j < 12 then (if j = 7 then 0x958015e17f40fb935777281797834f4c388 else 0) else (if j = 12 then 0x77001e50e5f25b73f50bf4510ec4f450d37 else 0))) else (if j < 80 then (if j < 72 then (if j = 46 then 0xbf43c8857f32b7c30f57461583bf9543bff else 0) else (if j = 72 then 0xd7694392afd8f9ffcdb4fc5bfb0def5dc6 else 0)) else (if j < 94 then (if j = 80 then 0x814014796ff74e45136f59caeeb9634eb9f else 0) else (if j = 94 then 0x12ec74f1c2e651de54b750900ffcede9d2a else 0)))) else (if j < 118 then (if j < 105 then (if j < 104 then (if j = 100 then 0x9600153d0dfdd363e37f4792ae94e956bd1 else 0) else (if j = 104 then 0x1f153fdb7ffc7dee91459046ff15dec14c else 0)) else (if j < 111 then (if j = 105 then 0xe73ff417ea2c560473e42e3a07f535293d2 else 0) else (if j = 111 then 0x8580144159f491d4738c5ccd1fe8fa54b75 else 0))) else (if j < 145 then (if j < 141 then (if j = 118 then 0x8c801e5111edd3a4a142df129d98c056dd9 else 0) else (if j = 141 then 0xb6832709b41678648f87618a3483d139bff else 0)) else (if j < 151 then (if j = 145 then 0x8e801fb50af690234d5ad6cf2e1c4766a4b else 0) else (if j = 151 then 0x8b1d409cbf40f0e84d24d4f1f3504ffd0a else 0))))) else (if j < 267 then (if j < 222 then (if j < 203 then (if j < 184 then (if j = 178 then 0xa7801589871c7f5443a2395136c7b62fbe3 else 0) else (if j = 184 then 0xef35f3e3642557977fb7413ae4690c4a7ff else 0)) else (if j < 211 then (if j = 203 then 0xa64093ad47ffd0052f845fcf4ed10a3ffd1 else 0) else (if j = 211 then 0xe1fcd5678e1f9725b7bd337ff5c4de52f9a else 0))) else (if j < 236 then (if j < 225 then (if j = 222 then 0xf377d29b883fd3f7e39d4c7394cdc4283ff else 0) else (if j = 225 then 0x97401e7560f08e65490aee0e3d49103f207 else 0)) else (if j < 265 then (if j = 236 then 0x8d4014f5c72879e4b78f4a0b88079243380 else 0) else (if j = 265 then 0x8300156530ff10a42368420fce053d593da else 0)))) else (if j < 297 then (if j < 270 then (if j < 268 then (if j = 267 then 0xb083c69dab36b9437f613257b62b28437ff else 0) else (if j = 268 then 0x11ea845e1edb8f1db8fc66ce7ffd18e24de else 0)) else (if j < 271 then (if j = 270 then 0x72801ee0e1f11893f11edc90cfac8b61189 else 0) else (if j = 271 then 0x1b7413cd4af34d0f4d536d801e6d5fd7def else 0))) else (if j < 321 then (if j < 304 then (if j = 297 then 0x10f053ad91f08e8f4d076804cffcffded9a else 0) else (if j = 304 then 0x98801f2178e2c9d50956dfcd0c64c558a71 else 0)) else (if j < 354 then (if j = 321 then 0x97401459d632bb14977536d218a7373c3b4 else 0) else (if j < 359 then (if j = 354 then 0xb6479791982c3783db66489424e760413ff else 0) else (if j = 359 then 0x1035c4f93fffd12f08b031cfaebcf3fe5a3 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 359 then (if j < 353 then (if j = 330 then 0x800019a9be9d559859f3949639922391d7d else 0) else (if j < 354 then (if j = 353 then 0x800018ba6da55847ed518f9e7999b094573 else 0) else (if j = 354 then 0x800016eda6aadbf76a5b8adcf9e1c796d6c else 0))) else (if j < 404 then (if j < 398 then (if j = 359 then 0x80001ad9825e25f88dcc969af7e24e6edf6 else 0) else (if j = 398 then 0x8038481df16b1b4ffca95ed755ee21d7618 else 0)) else (if j < 406 then (if j = 404 then 0x803ff9da3c6a89bd19c36e8f88933b6864e else 0) else (if j = 406 then 0x803ab8baba9b001cd9743d28698530a3a67 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 230 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 230 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 230 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 230 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 230 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 230 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 230 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 230 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 230 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 230 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 230 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 230 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 230 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 230 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 230 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 230 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 230 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 230 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 230 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 230 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 230 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 230 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 230 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 230 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 230 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 230 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 230. -/
theorem checked : Rows 230 231 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row230

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
