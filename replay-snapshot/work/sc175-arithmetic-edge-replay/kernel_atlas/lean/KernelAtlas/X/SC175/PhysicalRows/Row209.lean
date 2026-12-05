import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row209

private def orth (j : Nat) : Nat := (if j < 207 then (if j < 81 then (if j < 50 then (if j < 9 then (if j < 8 then (if j = 3 then 0x9180d229957d78036794535173e3ff43b97 else 0) else (if j = 8 then 0x7bfffe2962d954d4a139ca910df9d55d8fd else 0)) else (if j < 28 then (if j = 9 then 0x344670c20c6b41bffffc6c49f35d50ec3d9 else 0) else (if j = 28 then 0x79c01229907ff5f483684acf556bb6427c8 else 0))) else (if j < 61 then (if j < 52 then (if j = 50 then 0x7cbfff296853ce2f14d9ec091459bdee533 else 0) else (if j = 52 then 0x984011118266795493e95e9123f7de317d3 else 0)) else (if j < 73 then (if j = 61 then 0xccb85ffd604db6d48cdbd90cf4c7fc4a577 else 0) else (if j < 74 then (if j = 73 then 0x737fff01d34a8c8f20b2fb8cc49524f791f else 0) else (if j = 74 then 0xf9b4f227d4557af4d56a63fb31d7ff41545 else 0))))) else (if j < 137 then (if j < 106 then (if j < 89 then (if j = 81 then 0xf67d034bfd36bd95cd0b603ad297ff27194 else 0) else (if j = 89 then 0x73ffff3967e9cd43e956e14b6fd9834e912 else 0)) else (if j < 108 then (if j = 106 then 0x7c3fff2d58d79194bd36c9d0cf59c54192c else 0) else (if j < 133 then (if j = 108 then 0xd5f5bef95558fa03d8f4ffd295b3664f8c8 else 0) else (if j = 133 then 0xf2b9e25f9c39bf06b94a4a7ff38bf746ce5 else 0)))) else (if j < 146 then (if j < 143 then (if j = 137 then 0xfaf90297b55dfad475666ffff2338847d0e else 0) else (if j = 143 then 0xd0390ffd6c49f77400f7e6503583e746106 else 0)) else (if j < 153 then (if j = 146 then 0xd6f5affd435d75433d26d351f3ebfe59d36 else 0) else (if j < 198 then (if j = 153 then 0x8b3fff2502e55393e16fe3918d9de160092 else 0) else (if j = 198 then 0x80fffed92fdfcdf3b1d1f68e8f29085810c else 0)))))) else (if j < 283 then (if j < 241 then (if j < 232 then (if j < 219 then (if j = 207 then 0x9e001385ac66f8333b876c52534bae51366 else 0) else (if j = 219 then 0xea353ffd09613c82dcf5fc92a397cf56cd4 else 0)) else (if j < 239 then (if j = 232 then 0x747ffec5a050904efca9f7c6d5957be254c else 0) else (if j = 239 then 0x5300118e607c41fe2fa2794ca32d90e4366 else 0))) else (if j < 246 then (if j < 244 then (if j = 241 then 0xdaf8cffd544dbbf344e7fd4c949bd551102 else 0) else (if j = 244 then 0x7b3d1df99e4fcd9f1108ffcbe5e153e0cf6 else 0)) else (if j < 255 then (if j = 246 then 0xe0b43fdd0b6537c39509db96f42bff4a4f1 else 0) else (if j < 262 then (if j = 255 then 0xc8f3efad3b517344c92ec01434fbff4915d else 0) else (if j = 262 then 0x867f2ed17657488f551cffd0d3d948f44e4 else 0))))) else (if j < 360 then (if j < 334 then (if j < 293 then (if j = 283 then 0x4788a005e1a58f6e52fd6d8d23a5d6d1b73 else 0) else (if j = 293 then 0x81fffeb92452cd7fe115f587f539dbe80e0 else 0)) else (if j < 347 then (if j = 334 then 0x773ffe3dabe1124544cecbcbee76055152d else 0) else (if j < 356 then (if j = 347 then 0x7dfffe8d61ec547470e7d48c8dca2e604c5 else 0) else (if j = 356 then 0xaac0125dca4cf85463cf7d911347d03a76f else 0)))) else (if j < 378 then (if j < 363 then (if j = 360 then 0x86bffea8fdd193e42dc9dd558e21595a0e9 else 0) else (if j = 363 then 0xf7f27133a261fc2509885f3ff267d3544c8 else 0)) else (if j < 385 then (if j = 378 then 0x81fffef951ed4f03cd59f40bce79905c4d5 else 0) else (if j < 398 then (if j = 385 then 0x8992077b8a660019ba91b9a476b125d1cbc else 0) else (if j = 398 then 0xd3b9ff1cf94dbff4c8daf90e35cfa839538 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j = 378 then 0x800018d2646da2f6e1cb7a9d66b5fe90255 else 0) else (if j < 402 then (if j = 393 then 0x803ffafd3f9b7613f5378452e631fa7a752 else 0) else (if j = 402 then 0x8000171a295c917ca25f92d494ee639de57 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 209 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 209 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 209 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 209 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 209 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 209 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 209 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 209 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 209 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 209 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 209 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 209 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 209 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 209 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 209 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 209 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 209 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 209 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 209 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 209 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 209 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 209 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 209 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 209 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 209 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 209 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 209. -/
theorem checked : Rows 209 210 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row209

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
