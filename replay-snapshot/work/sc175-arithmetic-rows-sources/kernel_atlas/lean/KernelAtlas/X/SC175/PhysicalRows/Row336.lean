import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row336

private def orth (j : Nat) : Nat := (if j < 184 then (if j < 105 then (if j < 72 then (if j < 57 then (if j = 22 then 0x71401ddcf35afe833d75f997b2ef775d4f9 else 0) else (if j < 62 then (if j = 57 then 0x770fa4a4d08b55362ffd560f28b541d25 else 0) else (if j = 62 then 0x8bc6ffcbcf3cd648180ee920f3d7853c90 else 0))) else (if j < 94 then (if j < 83 then (if j = 72 then 0x56401e2976690cef04cdfe0ff4955edf10a else 0) else (if j = 83 then 0xf170336d0075fa33fbad5619323fff40786 else 0)) else (if j < 104 then (if j = 94 then 0x69401e091f728b3eb536ee143339bae40ed else 0) else (if j = 104 then 0x76401e5909640f9fe0e0ec89d54220d10fc else 0)))) else (if j < 158 then (if j < 151 then (if j < 122 then (if j = 105 then 0x8900145fce3bf9859d2d69782423a72e96f else 0) else (if j = 122 then 0x90c20ee4f25c38f3f15ad598828fff4ed46 else 0)) else (if j < 157 then (if j = 151 then 0x5cc0be4529618a4ffd1df5cfd4c995ec4b5 else 0) else (if j = 157 then 0xfb2c341d129f39c277323058833fff5a780 else 0))) else (if j < 180 then (if j < 168 then (if j = 158 then 0x82401e952a497c53e54eeb13a39fc34c140 else 0) else (if j = 168 then 0xffadf31cc88ffc435b993496635fd3483ff else 0)) else (if j < 182 then (if j = 180 then 0xe97a0420f4493dd413ff7f17910ba53bbb6 else 0) else (if j = 182 then 0xeff1828d06737c44b39a4f128447933ebff else 0))))) else (if j < 275 then (if j < 224 then (if j < 197 then (if j < 193 then (if j = 184 then 0x77801397e54b3ad44d497dbb13039a37921 else 0) else (if j = 193 then 0x102f8dc0edd28bc5863cffd42d3cc66311e else 0)) else (if j < 211 then (if j = 197 then 0x71004493ff60361221759a38321f4e37d60 else 0) else (if j = 211 then 0x94c0331fff46bb159d095c7d82abdc38550 else 0))) else (if j < 263 then (if j < 259 then (if j = 224 then 0xfff72408b9793f72e3b14857c1ebaf51bf4 else 0) else (if j = 259 then 0x7c011d991f54ffc42923ffd383335f55149 else 0)) else (if j < 268 then (if j = 263 then 0x6b32f2109e945d4c1fdf9cffffcc74a92a else 0) else (if j = 268 then 0x76c01cf4bc784f1f3567d85144aa30d7cd1 else 0)))) else (if j < 364 then (if j < 312 then (if j < 291 then (if j = 275 then 0x5e401dd4f6573e54613cfbd7d40f6945d11 else 0) else (if j = 291 then 0x6786f9c70e050b555c8ffd79cc9596047c else 0)) else (if j < 359 then (if j = 312 then 0x22bfff1d3befcbb628fae40e2ed5e3408f4 else 0) else (if j = 359 then 0x53c4be1d7e670a5f14f5ffd2643d4ce10fd else 0))) else (if j < 381 then (if j < 374 then (if j = 364 then 0x7fc0944bff44fae534e27db9f30b9321d8f else 0) else (if j = 374 then 0x62453d050657fe448955ffd584971b51d22 else 0)) else (if j < 395 then (if j = 381 then 0x12b7bf1d0df309552d80ffcd3e995f540da else 0) else (if j = 395 then 0x69001e648c61bea43d5df759f2eba749cfc else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 381 then (if j < 330 then (if j = 297 then 0x800014d68797e7a4aa406129e6fe2475626 else 0) else (if j < 373 then (if j = 330 then 0x800018f5b695104932697cdd5791c59ce1c else 0) else (if j = 373 then 0x8000188abc791579d1728866b77dac96190 else 0))) else (if j < 396 then (if j < 386 then (if j = 381 then 0x800017ca806fe0b7b9d6686854b22c97625 else 0) else (if j = 386 then 0x803ff3419bb76de84dc7a6dfe1fdfac0deb else 0)) else (if j < 397 then (if j = 396 then 0x803ff8558bb21b4829db8b5feac5c0701a4 else 0) else (if j = 397 then 0x803ff85263b3d09b64d77c19f4eaba682de else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 336 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 336 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 336 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 336 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 336 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 336 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 336 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 336 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 336 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 336 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 336 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 336 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 336 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 336 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 336 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 336 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 336 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 336 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 336 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 336 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 336 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 336 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 336 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 336 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 336 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 336 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 336. -/
theorem checked : Rows 336 337 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row336

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
