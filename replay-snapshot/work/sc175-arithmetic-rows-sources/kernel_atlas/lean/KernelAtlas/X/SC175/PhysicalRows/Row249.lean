import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row249

private def orth (j : Nat) : Nat := (if j < 183 then (if j < 131 then (if j < 42 then (if j < 29 then (if j = 11 then 0x7880148d30fd0e2fc8e44adb1ed114f089a else 0) else (if j < 33 then (if j = 29 then 0x6e0014af7551d0ffb51e487a247962ee504 else 0) else (if j = 33 then 0xe2b8cf31684fc96ffcf8e5a0a46865ed92b else 0))) else (if j < 85 then (if j = 42 then 0x7c0015af4d4bd42ff8da3cfc24d103e298b else 0) else (if j < 126 then (if j = 85 then 0x610224f1aaffcfaf3c5255275d152edf048 else 0) else (if j = 126 then 0xf72f9de14a4ed87ffc7ddb9254fc9dfbda2 else 0)))) else (if j < 135 then (if j < 132 then (if j = 131 then 0x688055c3334219e2dfff23f3945d658c78b else 0) else (if j < 134 then (if j = 132 then 0x5783a59f3a4b12affd0a383de5015cd9143 else 0) else (if j = 134 then 0x6a442582f35b123ffd1f4afda4116ec5574 else 0))) else (if j < 139 then (if j = 135 then 0x7d00146539efca4fe9504ad53f0964ea4b4 else 0) else (if j < 161 then (if j = 139 then 0x4c83b48f5569154247ff297c33898768b8c else 0) else (if j = 161 then 0x177cd68ba255be2005834affc1d7f2614ed else 0))))) else (if j < 248 then (if j < 215 then (if j < 189 then (if j = 183 then 0xeff36eb97947938ffc84cc57365431f81b5 else 0) else (if j < 196 then (if j = 189 then 0x4e4013db637e54627fc933faf40d55567d0 else 0) else (if j = 196 then 0x6045964af44e94cffcf538bef51140c21a4 else 0))) else (if j < 217 then (if j = 215 then 0x634015d96af24f8f8c7c3fa10dc559e04a7 else 0) else (if j < 240 then (if j = 217 then 0xf4aecedd5e35d79ffc9ce715b6184defd77 else 0) else (if j = 240 then 0xe8740d9d464ed37ffce2ec96e404e2e097a else 0)))) else (if j < 280 then (if j < 264 then (if j = 248 then 0x7c80143161fb074ff5365a58fd8d8af6842 else 0) else (if j < 269 then (if j = 264 then 0x8100152f994a93df00f443f5b5591afb537 else 0) else (if j = 269 then 0x6580162f5f43150fd8c32bfaa5e511e6982 else 0))) else (if j < 328 then (if j < 313 then (if j = 280 then 0x7c80158b7e5bcf5fccc9433c13b94fe8d53 else 0) else (if j = 313 then 0xfcadae9d063dda6ffcb6fa8d4504d9f5d52 else 0)) else (if j < 335 then (if j = 328 then 0xf0f05ec8ff42949ffcfdfe14f46cd6ea11f else 0) else (if j = 335 then 0x1b3a76c3784d7ff1b13835bb8227dc62584 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 331 then (if j < 217 then (if j < 134 then (if j = 126 then 0x800016b6638d1ef7a5e461d77966078fa64 else 0) else (if j = 134 then 0x80001706139ca4544a647c4e1a05f398e58 else 0)) else (if j < 296 then (if j = 217 then 0x80001722117924371a3a6055093a3f94252 else 0) else (if j = 296 then 0x800015117f95ec65caad6254d932b68361a else 0))) else (if j < 377 then (if j < 355 then (if j = 331 then 0x80001802916294db55c389df96558699261 else 0) else (if j = 355 then 0x80001825d76cd8eb3a1177d0b9c59cb5235 else 0)) else (if j < 387 then (if j = 377 then 0x80001715f78cd84a59f77a1309e593a5e46 else 0) else (if j < 402 then (if j = 387 then 0x800015ed5b8ba03a3e6a6dd2ca4562ae671 else 0) else (if j = 402 then 0x800016c7066048bbfe3f91a2c591489ca70 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 249 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 249 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 249 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 249 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 249 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 249 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 249 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 249 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 249 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 249 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 249 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 249 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 249 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 249 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 249 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 249 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 249 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 249 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 249 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 249 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 249 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 249 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 249 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 249 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 249 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 249 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 249. -/
theorem checked : Rows 249 250 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row249

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
