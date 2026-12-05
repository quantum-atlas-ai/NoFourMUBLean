import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row111

private def orth (j : Nat) : Nat := (if j < 177 then (if j < 97 then (if j < 59 then (if j < 35 then (if j < 31 then (if j = 16 then 0x8240149964f9490ed94a5387cf3985e3955 else 0) else (if j = 31 then 0xba846393752e15f94b3f403773b185467ff else 0)) else (if j < 43 then (if j = 35 then 0xa1c2a54544ffce15732f4710ad6191473d4 else 0) else (if j = 43 then 0x9b001498c9fe8c4fc9614d826ec556dee22 else 0))) else (if j < 77 then (if j < 75 then (if j = 59 then 0x10731f4d14ffd054b0e9fd907ef1033cd51 else 0) else (if j = 75 then 0x24fc2fecf4ffc4b4bd98e094fd2c2d4ae8c else 0)) else (if j < 78 then (if j = 77 then 0xe8f438a16c2ffa53b71b36dbf48f5f39bff else 0) else (if j = 78 then 0xba0044c7ff16d2178f71227de4857f3e7ff else 0)))) else (if j < 124 then (if j < 109 then (if j < 99 then (if j = 97 then 0xdc3946a98d0bbc860f505f8f258bff27f91 else 0) else (if j = 99 then 0xb6807627c5029866d76d1fff445cf7607ff else 0)) else (if j < 117 then (if j = 109 then 0x9682b37910f88bcf51a068c01dc194d3e08 else 0) else (if j = 117 then 0xeb43e84a4ffd4f43560ea98ee5ca551d46 else 0))) else (if j < 144 then (if j < 136 then (if j = 124 then 0x18b42f74b4ffcfd39d8dce971ef813639f6 else 0) else (if j = 136 then 0xb000149fa03296a78b233576c57dad3fbb6 else 0)) else (if j < 149 then (if j = 144 then 0x94801657a62757e5e3322fbcb6f53e56723 else 0) else (if j < 155 then (if j = 149 then 0x9840161900fed2845f4137946e6d3c5af9a else 0) else (if j = 155 then 0xefb6c7456d0eff8433833d923577e02b3ff else 0)))))) else (if j < 279 then (if j < 208 then (if j < 191 then (if j < 190 then (if j = 177 then 0xf87669415c23fa42e76946532377e63cfff else 0) else (if j = 190 then 0x92001514e0f24efeed6852481dc970e11d1 else 0)) else (if j < 200 then (if j = 191 then 0xdafc95a57434fff4075024993857783c75d else 0) else (if j = 200 then 0x56e7f0065ffd9639960de992fc85561d26 else 0))) else (if j < 230 then (if j < 210 then (if j = 208 then 0x8940150bbf3ed8152f383c7459099036f1e else 0) else (if j = 210 then 0x8f8355c4f2ffd2451b344217dcdd37453f9 else 0)) else (if j < 247 then (if j = 230 then 0x7a8015ccd1fe8fa54b7544159f491d4738c else 0) else (if j < 258 then (if j = 247 then 0x15752ffcf5ffcf12f95eea50eec04f609c8 else 0) else (if j = 258 then 0x96d9ed4d4f8d79478fcef12cffce54c104 else 0))))) else (if j < 325 then (if j < 290 then (if j < 289 then (if j = 279 then 0xe4ad693d8e2475e43f255594c3b7793e7ff else 0) else (if j = 289 then 0x718044a584f90b7f48e6464e4ffd3bf5cf2 else 0)) else (if j < 299 then (if j = 290 then 0x8440150534fd8b06235d53511eb17b3a394 else 0) else (if j = 299 then 0x8c0014c50af850ef1d1042ce2dc12bf799a else 0))) else (if j < 344 then (if j < 337 then (if j = 325 then 0x7700b3dd51f6cc0fa1345f054ffd3ce0973 else 0) else (if j = 337 then 0xe3f15819600bfb35bf4a6890c347ff2b3d6 else 0)) else (if j < 371 then (if j = 344 then 0x8602046d3cffd0361b2255d4ccc55b377f4 else 0) else (if j < 390 then (if j = 371 then 0x7cc0148168f5081ee16a68c24fa1a1cc97e else 0) else (if j = 390 then 0x8400152d29fa50848f7847d08f692a5238e else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 371 then (if j < 344 then (if j = 299 then 0x800019b9aa5e661985ae8b2318da3274d68 else 0) else (if j < 348 then (if j = 344 then 0x800015ce494a660a52278260e89e339c91c else 0) else (if j = 348 then 0x800015be5e34314959f96cdef80abd8cd6c else 0))) else (if j < 398 then (if j < 394 then (if j = 371 then 0x80001812ca78a282da7184e8b7da0b77984 else 0) else (if j = 394 then 0x8000189ec5999448dd338863c99d9996d48 else 0)) else (if j < 401 then (if j = 398 then 0x803fface099719ccd4165d50f8f2ed7567f else 0) else (if j = 401 then 0x803cb8f48e59621a471ebe1dea2195c3001 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 111 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 111 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 111 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 111 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 111 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 111 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 111 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 111 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 111 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 111 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 111 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 111 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 111 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 111 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 111 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 111 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 111 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 111 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 111 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 111 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 111 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 111 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 111 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 111 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 111 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 111 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 111. -/
theorem checked : Rows 111 112 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row111

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
