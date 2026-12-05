import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row373

private def orth (j : Nat) : Nat := (if j < 160 then (if j < 128 then (if j < 2 then (if j = 0 then 0x22fd04d0cdfc94240bc942145f2cfd3b3ff else 0) else (if j < 84 then (if j = 2 then 0x4f86d49fff3f96f47b4f3d7857f14836b69 else 0) else (if j = 84 then 0x3ffff5f89be418139bf133d7dfd8eb57f73 else 0))) else (if j < 136 then (if j = 128 then 0x393c8600c4f716443b6d3698bd25254bbff else 0) else (if j < 147 then (if j = 136 then 0x85fff5c110e1122fd4e6480f9e7cf9e85af else 0) else (if j = 147 then 0x1d3ae424eff99254d3c84151fe655d39fff else 0)))) else (if j < 251 then (if j < 177 then (if j = 160 then 0x5606248fff3497d58f2d39b69639683afcf else 0) else (if j < 229 then (if j = 177 then 0x8d3ffea0e6d82204ccbfe2937f7cd7698e4 else 0) else (if j = 229 then 0x3b7a5570ead8d853ffd44c95effcec51f3e else 0))) else (if j < 302 then (if j < 266 then (if j = 251 then 0x3bfff62891f857234fbf35d9bf04b94cfe1 else 0) else (if j = 266 then 0x6c40241bff2756863b683a3cd54d17437d4 else 0)) else (if j < 397 then (if j = 302 then 0x2c3b04350be2564433f04c916ffd1f4a772 else 0) else (if j = 397 then 0x70a9739774a5543f38014c70ba5974b48e8 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 250 then (if j < 150 then (if j < 78 then (if j < 67 then (if j < 31 then (if j = 25 then 0x8000170a2d951ef835c1792bc8b958a4948 else 0) else (if j = 31 then 0x800016ea2880a086667b74f095f9cb8a1b3 else 0)) else (if j < 77 then (if j = 67 then 0x800018f5778ce139b19a80a5471dcdafd58 else 0) else (if j = 77 then 0x8000183de07bd7b896836b2dd57d9395e2e else 0))) else (if j < 138 then (if j < 97 then (if j = 78 then 0x8000184e756e9ff5d24b7f317625c882992 else 0) else (if j = 97 then 0x8000151a9855e7a9d9dc56ed760a24a9583 else 0)) else (if j < 144 then (if j = 138 then 0x803ff8b9eeb16026518a4aede5a60b9be13 else 0) else (if j = 144 then 0x8000190ae85e6804fd9f8af436e1c47a92b else 0)))) else (if j < 200 then (if j < 163 then (if j < 155 then (if j = 150 then 0x8000194e66879829a53e8a2dc7a933a2956 else 0) else (if j = 155 then 0x800016da4a5f1f991a455dee25b1d49f5ea else 0)) else (if j < 191 then (if j = 163 then 0x8000178608a1d96869e07eebd8ed60a1d26 else 0) else (if j = 191 then 0x8000182e49611af9ae0e5c2f261da9a39e0 else 0))) else (if j < 237 then (if j < 208 then (if j = 200 then 0x803ff92814cb6cd1d7326170187d6a9ad86 else 0) else (if j = 208 then 0x800018ea3b63a3c721fa84ee66ade97e17a else 0)) else (if j < 245 then (if j = 237 then 0x800019416784e559818082a576d5e2ab15d else 0) else (if j = 245 then 0x800017be6e93dc88098978ade8a148a5d39 else 0))))) else (if j < 355 then (if j < 336 then (if j < 279 then (if j < 255 then (if j = 250 then 0x80001a214871238a89927f61e659ebb4592 else 0) else (if j = 255 then 0x803ff531d145f4f77a9faf241a28ed7fd8d else 0)) else (if j < 287 then (if j = 279 then 0x800016be1f7c9ca79a906b2cc53dd092221 else 0) else (if j = 287 then 0x8000196a4a78d5b9d5a8936cf7194e9cd5d else 0))) else (if j < 344 then (if j < 337 then (if j = 336 then 0x800018866b77dac9619088abc791579d172 else 0) else (if j = 337 then 0x800014e66763e718fe2160e8f5e6439a5ca else 0)) else (if j < 346 then (if j = 344 then 0x803ff939ab769adeb0d4aa2a27cd2de0813 else 0) else (if j = 346 then 0x803ffc599ec4d72435b93da8762e769123e else 0)))) else (if j < 366 then (if j < 358 then (if j < 357 then (if j = 355 then 0x803ba6de092c5d4f71df3fe595999affda9 else 0) else (if j = 357 then 0x800015cdd4879f68ba7872ed87adaa90587 else 0)) else (if j < 362 then (if j = 358 then 0x800016e26d53de49ea2e5caad629e0a05f6 else 0) else (if j = 362 then 0x803ff8a5adb9a794b59e5226e57a2195e75 else 0))) else (if j < 390 then (if j < 368 then (if j = 366 then 0x803ff7ff0d1070250a6f53bb72b6819417e else 0) else (if j = 368 then 0x800015bd3396a239867f5bda78ca449f9f6 else 0)) else (if j < 405 then (if j = 390 then 0x803ffc8572acda4bd021b526666575d0876 else 0) else (if j = 405 then 0x803f05abff685b3595de757db8b129830ef else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 373 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 373 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 373 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 373 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 373 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 373 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 373 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 373 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 373 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 373 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 373 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 373 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 373 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 373 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 373 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 373 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 373 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 373 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 373 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 373 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 373 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 373 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 373 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 373 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 373 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 373 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 373. -/
theorem checked : Rows 373 374 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row373

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
