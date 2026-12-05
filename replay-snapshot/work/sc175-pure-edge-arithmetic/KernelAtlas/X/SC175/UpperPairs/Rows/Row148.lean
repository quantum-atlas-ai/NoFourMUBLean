import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row148
private def orth (j : Nat) : Nat := (if j < 264 then (if j < 212 then (if j < 183 then (if j < 161 then (if j = 156 then 0x1c3c35838d387ff44123277b03a34e6d5c7 else 0) else (if j = 161 then 0x2dfff30b9b5c7eb29d9f4879b21bb183cff else 0)) else (if j < 189 then (if j = 183 then 0xecf01fe13551d67e4c91d05716a438ffd6f else 0) else (if j < 196 then (if j = 189 then 0x4140e1e77b909572c7c34dfff3b54a33fc5 else 0) else (if j = 196 then 0x5443d4d32b5216efc4fa48bff5390cc596e else 0)))) else (if j < 240 then (if j < 215 then (if j = 212 then 0xdfafdfdc79825c3007c3e2571390ab6bfc8 else 0) else (if j < 217 then (if j = 215 then 0x6680152d5ddd95ce34f951de3df928c7514 else 0) else (if j = 217 then 0xefabbffd164119ae84abe356366c5af5944 else 0))) else (if j < 248 then (if j = 240 then 0xf4332ffcdd54943f3cc0f7d6b3d8c5f1d34 else 0) else (if j < 253 then (if j = 248 then 0x7dc0135971e68c5ec1a96c57ad3578e048f else 0) else (if j = 253 then 0x5a0012c7556d589403bc55ba72a18e5f74f else 0))))) else (if j < 296 then (if j < 278 then (if j < 269 then (if j = 264 then 0x758013bf8756964eb91e5a74855912fdcf1 else 0) else (if j = 269 then 0x57001523614998df60cc41f8c64500ec52c else 0)) else (if j < 280 then (if j = 278 then 0x7280137d84f4515e991170214ce122d587c else 0) else (if j < 282 then (if j = 280 then 0x74c014379064d0bf18fe573aa3a93deb924 else 0) else (if j = 282 then 0x167816cb7546fc92f139493ff3579b37d8d else 0)))) else (if j < 335 then (if j < 313 then (if j = 296 then 0xe0f29fed504bd21e74c8d1a2767001e615f else 0) else (if j < 328 then (if j = 313 then 0xf72abffcc7481b1ea0c0f78f1508e7fbd1a else 0) else (if j = 328 then 0xeb6d2ffcb74e567e9505f416b4c0e6ea506 else 0))) else (if j < 369 then (if j = 335 then 0x2ebdb40b7a53fff3d94038b5524fa383585 else 0) else (if j < 404 then (if j = 369 then 0x3e43a40b8a7e15f0bfee36bfc590fa33bff else 0) else (if j = 404 then 0xe9e94f1cad481a0ead20de5315292fffcde else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 377 then (if j = 355 then 0x800019e9eb60d62af1fa9c9558799598624 else 0) else (if j < 396 then (if j = 377 then 0x800017de2b9a96b8d1d59ad798b59c88e31 else 0) else (if j = 396 then 0x80001a9dada95b497cf49796e951fb885c3 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 148 orth unbiased (148 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 4 (fun d => checkPair 148 orth unbiased (148 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 148 pass both released edge tests. -/
theorem checked : Rows 148 149 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row148

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
