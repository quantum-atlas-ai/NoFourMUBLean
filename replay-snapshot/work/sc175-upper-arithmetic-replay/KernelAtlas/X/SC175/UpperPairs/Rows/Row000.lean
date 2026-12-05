import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row000
private def orth (j : Nat) : Nat := (if j < 168 then (if j < 94 then (if j < 70 then (if j < 22 then (if j < 12 then (if j = 6 then 0x897ff7dd49447593238d311774bf7659bba else 0) else (if j = 12 then 0x853f28610c373a036388271a944f8a47bff else 0)) else (if j < 45 then (if j = 22 then 0x72c01d2944d7a1c51cb0e60f7f79485f0d0 else 0) else (if j = 45 then 0xfc7076f4ede3941ffc883b4e5f30b7e7e0c else 0))) else (if j < 72 then (if j < 71 then (if j = 70 then 0xf436f5a597e90f1fa4813f8f6fcccaffd51 else 0) else (if j = 71 then 0xea6ec631a7e28fdf4874424f7ffce7e717e else 0)) else (if j < 83 then (if j = 72 then 0x88bff57f944997a39389413718b12840b36 else 0) else (if j = 83 then 0xeb78652cf5ee93734bfc3e560ffcc44a7bb else 0)))) else (if j < 145 then (if j < 118 then (if j < 104 then (if j = 94 then 0x83bff4838f47d5e56b7a43b4f6b5773839f else 0) else (if j = 104 then 0x84fff543e03291b4e7b22afca6694c3dfad else 0)) else (if j < 122 then (if j = 118 then 0x7ebff70539273ad46fa339d4a4efba3cfe6 else 0) else (if j = 122 then 0xa2001da0e8e05d04a537cd542e40b66f585 else 0))) else (if j < 157 then (if j < 151 then (if j = 145 then 0x803ff8254f2fb513ef9f55d0f383cd4dfb6 else 0) else (if j = 151 then 0x85bff44bd74353147bbb3a3728b15528784 else 0)) else (if j < 158 then (if j = 157 then 0xf1b4b594eaef569233ff23549fb8e367fba else 0) else (if j = 158 then 0x90801d8d5fd619554500de500d6d146258f else 0))))) else (if j < 270 then (if j < 224 then (if j < 180 then (if j < 172 then (if j = 168 then 0xe9344570f5f453431fe42c545ee11150fff else 0) else (if j = 172 then 0xecf7465938e5cc5ffcd855076ff4f5d6dea else 0)) else (if j < 182 then (if j = 180 then 0xd37a047d49e80e14bbe956922ffd163cb7c else 0) else (if j = 182 then 0xd8b584ad46f011c423ab44135da145443ff else 0))) else (if j < 259 then (if j < 225 then (if j = 224 then 0xd936655524e38ff423f239113ffd3954780 else 0) else (if j = 225 then 0x837ff5795643b9e47385251807376749f8f else 0)) else (if j < 268 then (if j = 259 then 0x86001e6169e599e51087f28cce7d2450965 else 0) else (if j = 268 then 0x867ff3b3a93894367fa73fb7f5795235bfe else 0)))) else (if j < 292 then (if j < 275 then (if j < 271 then (if j = 270 then 0x84be192144333503c3684dd6c29b94493ff else 0) else (if j = 271 then 0x8bfff5b3bf2c95243fc2333e96c8ea4f772 else 0)) else (if j < 288 then (if j = 275 then 0x69c01bd55bda9e2608e2ddd2ce297a4c128 else 0) else (if j = 288 then 0xf52f866d68e4159f9c2d3214fffca6fad58 else 0))) else (if j < 304 then (if j < 297 then (if j = 292 then 0xdbb3c5cdebd58e0e94c659cefffcfee012d else 0) else (if j = 297 then 0x883ff4af743d9575a7ab44fad5c10b4d391 else 0)) else (if j < 322 then (if j = 304 then 0x893ff571783ab7646fb1391057438e50379 else 0) else (if j < 373 then (if j = 322 then 0xf130e54175e110fffca95d0b8fc4b1e7d94 else 0) else (if j = 373 then 0xdd7d042145f2cfd3b3ff4d0cdfc94240bc9 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 374 then (if j = 297 then 0x80001695efa9a6b6a5b17fdba89a2b8f5b9 else 0) else (if j = 374 then 0x80001961cc659bd92e3f5525c655ff94a6a else 0)) else (if j < 405 then (if j = 403 then 0x803fdcd7ff6097c3250620ed19d0f1b7a69 else 0) else (if j = 405 then 0x8039e51121962523cbffafdcc91d8276dd1 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 0 orth unbiased (0 + (384 + d))) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 0 orth unbiased (0 + (400 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 0 pass both released edge tests. -/
theorem checked : Rows 0 1 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window400
end Row000

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
