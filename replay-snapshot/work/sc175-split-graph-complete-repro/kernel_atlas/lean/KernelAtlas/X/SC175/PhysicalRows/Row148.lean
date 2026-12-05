import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row148

private def orth (j : Nat) : Nat := (if j < 189 then (if j < 126 then (if j < 42 then (if j < 33 then (if j < 29 then (if j = 11 then 0x7b0013a513f2545ec9455b984f0cdfdecf1 else 0) else (if j = 29 then 0x61c012cb7162d1ff5d5c5db9847d5fed0c0 else 0)) else (if j < 40 then (if j = 33 then 0xdbb3effd1d5c0e2e0910db60952c83e7120 else 0) else (if j = 40 then 0xfcb28e9c0170e4417bf4ed94d360b775799 else 0))) else (if j < 85 then (if j < 79 then (if j = 42 then 0x72c0143b5e5496ff4d0154fb14f0e4e1d55 else 0) else (if j = 79 then 0x4d8013ab6c70dac24ba945be648d0152798 else 0)) else (if j < 88 then (if j = 85 then 0x62c014257dfb54ee849e6266cdb0d4c98a5 else 0) else (if j < 113 then (if j = 88 then 0xe7edeef0016b221277daf1d7830d0867b59 else 0) else (if j = 113 then 0x173b0567b752bdd19166527ff2a7f8480f7 else 0))))) else (if j < 135 then (if j < 131 then (if j < 130 then (if j = 126 then 0xef2bfef10d59da9e4496da933530b5ffd62 else 0) else (if j = 130 then 0xea338ffd344d139e94bce65a95f44fe4d5f else 0)) else (if j < 132 then (if j = 131 then 0x5d8054535c50d9c2c7ff3e38e3495175782 else 0) else (if j < 134 then (if j = 132 then 0x46c223d36c51d3bffd20497eb51d42deced else 0) else (if j = 134 then 0x5f0193832765133fd53d5b3ff3dd4ac653b else 0)))) else (if j < 156 then (if j < 139 then (if j = 135 then 0x7ec013653fe18f9eadbe5dd22f054cd84fa else 0) else (if j = 139 then 0x4245b373617ad6025be341bff369764b77e else 0)) else (if j < 161 then (if j = 156 then 0x1c3c35838d387ff44123277b03a34e6d5c7 else 0) else (if j < 183 then (if j = 161 then 0x2dfff30b9b5c7eb29d9f4879b21bb183cff else 0) else (if j = 183 then 0xecf01fe13551d67e4c91d05716a438ffd6f else 0)))))) else (if j < 269 then (if j < 217 then (if j < 212 then (if j < 196 then (if j = 189 then 0x4140e1e77b909572c7c34dfff3b54a33fc5 else 0) else (if j = 196 then 0x5443d4d32b5216efc4fa48bff5390cc596e else 0)) else (if j < 215 then (if j = 212 then 0xdfafdfdc79825c3007c3e2571390ab6bfc8 else 0) else (if j = 215 then 0x6680152d5ddd95ce34f951de3df928c7514 else 0))) else (if j < 248 then (if j < 240 then (if j = 217 then 0xefabbffd164119ae84abe356366c5af5944 else 0) else (if j = 240 then 0xf4332ffcdd54943f3cc0f7d6b3d8c5f1d34 else 0)) else (if j < 253 then (if j = 248 then 0x7dc0135971e68c5ec1a96c57ad3578e048f else 0) else (if j < 264 then (if j = 253 then 0x5a0012c7556d589403bc55ba72a18e5f74f else 0) else (if j = 264 then 0x758013bf8756964eb91e5a74855912fdcf1 else 0))))) else (if j < 313 then (if j < 280 then (if j < 278 then (if j = 269 then 0x57001523614998df60cc41f8c64500ec52c else 0) else (if j = 278 then 0x7280137d84f4515e991170214ce122d587c else 0)) else (if j < 282 then (if j = 280 then 0x74c014379064d0bf18fe573aa3a93deb924 else 0) else (if j < 296 then (if j = 282 then 0x167816cb7546fc92f139493ff3579b37d8d else 0) else (if j = 296 then 0xe0f29fed504bd21e74c8d1a2767001e615f else 0)))) else (if j < 335 then (if j < 328 then (if j = 313 then 0xf72abffcc7481b1ea0c0f78f1508e7fbd1a else 0) else (if j = 328 then 0xeb6d2ffcb74e567e9505f416b4c0e6ea506 else 0)) else (if j < 369 then (if j = 335 then 0x2ebdb40b7a53fff3d94038b5524fa383585 else 0) else (if j < 404 then (if j = 369 then 0x3e43a40b8a7e15f0bfee36bfc590fa33bff else 0) else (if j = 404 then 0xe9e94f1cad481a0ead20de5315292fffcde else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 377 then (if j = 355 then 0x800019e9eb60d62af1fa9c9558799598624 else 0) else (if j < 396 then (if j = 377 then 0x800017de2b9a96b8d1d59ad798b59c88e31 else 0) else (if j = 396 then 0x80001a9dada95b497cf49796e951fb885c3 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 148 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 148 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 148 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 148 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 148 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 148 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 148 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 148 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 148 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 148 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 148 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 148 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 148 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 148 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 148 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 148 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 148 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 148 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 148 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 148 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 148 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 148 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 148 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 148 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 148 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 148 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 148. -/
theorem checked : Rows 148 149 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row148

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
