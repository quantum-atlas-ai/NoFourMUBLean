import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row008
private def orth (j : Nat) : Nat := (if j < 194 then (if j < 132 then (if j < 85 then (if j < 29 then (if j < 23 then (if j = 11 then 0xd9f5255925d8d2c42bec48165ffd1048f49 else 0) else (if j = 23 then 0x7f8017a93a3f77a2efa933d454d79c533ce else 0)) else (if j < 42 then (if j = 29 then 0xed73c383eb3f8ee62bbe3638c6358921fff else 0) else (if j = 42 then 0xfff95467f93d129383f2333ec791092efa0 else 0))) else (if j < 103 then (if j < 86 then (if j = 85 then 0xec75e60ce1e6d4e2d3ff365b8f14ce443cd else 0) else (if j = 86 then 0x7b4017a9032b7bb4339e3c157447e73d7cc else 0)) else (if j < 116 then (if j = 103 then 0x86fff6e56fd30e9ee0ec60cb8f7d19c85ac else 0) else (if j < 120 then (if j = 116 then 0x7f3ffcd933d7a1c5c0ace3d24f797b550a0 else 0) else (if j = 120 then 0xa2801708e03e3e1313c113d905efae457e3 else 0))))) else (if j < 156 then (if j < 135 then (if j < 134 then (if j = 132 then 0xf76d44dfff33cf751bbe277c56e55c317c4 else 0) else (if j = 134 then 0xee3454f3a52d12c65ba92ebe3425264d7ff else 0)) else (if j < 152 then (if j = 135 then 0xd6b5f4b552dccf6477fb40d0fffd5a4b368 else 0) else (if j = 152 then 0x867ff615a9e8cf6f546435535f4107fa935 else 0))) else (if j < 174 then (if j < 161 then (if j = 156 then 0x79fffe1969e31715ec99ec8fbded4446979 else 0) else (if j = 161 then 0x857ffd791ad01ef5cce5c9917fa5097190b else 0)) else (if j < 176 then (if j = 174 then 0x96c0159d40327cc4a79b2e9526779f38bd5 else 0) else (if j < 181 then (if j = 176 then 0x43c707962e323bdd9c013950768b58dd1a6 else 0) else (if j = 181 then 0x833e6659f0d64d9e38ba4f91fffd21e0503 else 0)))))) else (if j < 278 then (if j < 221 then (if j < 209 then (if j < 196 then (if j = 194 then 0x863ff6f947d0540e58e44b11bd7d1ddbdce else 0) else (if j = 196 then 0xfb6f4603d92c939403bd27bff6d9024af80 else 0)) else (if j < 215 then (if j = 209 then 0x847ffca910df9d55d8fde2962d954d4a139 else 0) else (if j = 215 then 0xe7b545e10fd9d3138bff2b967f9d2658f7b else 0))) else (if j < 256 then (if j < 248 then (if j = 221 then 0x893ff65525de50ffd0ca558aeeb4edd6609 else 0) else (if j = 248 then 0xdcf9c47934ed0c84cfff3ad1deed7433ffb else 0)) else (if j < 264 then (if j = 256 then 0x7e7ff58dafe30c4fa4b55a0a8fb107e057c else 0) else (if j < 269 then (if j = 264 then 0xee761387ff500fe44bcf3df6b8a58816794 else 0) else (if j = 269 then 0xfaee7573ff4d53e25b9c2b3799e96329f57 else 0))))) else (if j < 319 then (if j < 284 then (if j < 280 then (if j = 278 then 0xdd77d53527e89263e3cb3c97fdd92b3bfff else 0) else (if j = 280 then 0xf3fb43cffd3c8cb61bcd31bff4f5742c3db else 0)) else (if j < 307 then (if j = 284 then 0x8d81687d2f4377035f5e301b33eb624cbff else 0) else (if j < 311 then (if j = 307 then 0xe27624f937ed922333e82e12ae894f4bfff else 0) else (if j = 311 then 0x9f8015411f4afc63d3ab1a57078f9c4ff69 else 0)))) else (if j < 341 then (if j < 335 then (if j = 319 then 0x4206fab9a700722e74eb3b51956f71c820f else 0) else (if j = 335 then 0x833ffe6d0fe3dcd530ade2108f44f45a942 else 0)) else (if j < 349 then (if j = 341 then 0x8b7ff65144e3d36f449140d07e10ebebdd8 else 0) else (if j < 380 then (if j = 349 then 0x827ff689b7dbcc8e34e44fce5ed543da57b else 0) else (if j = 380 then 0x754016595534f7d493a149d0b5bbb447790 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 396 then (if j < 377 then (if j < 355 then (if j = 341 then 0x8000192dec652808959078a516965371610 else 0) else (if j = 355 then 0x800017f28f2ca06ae2064b66e6762b9b231 else 0)) else (if j < 380 then (if j = 377 then 0x8000155ac57261a8a5d95965364a5f90e14 else 0) else (if j < 391 then (if j = 380 then 0x8000164ec4869eb9594d69e5f839bd999c9 else 0) else (if j = 391 then 0x800018de4543ec15ce4184a637f9b6779f9 else 0)))) else (if j < 402 then (if j < 400 then (if j = 396 then 0x803ffa2b1d6e63d694bf3a34e0cf226f2b9 else 0) else (if j = 400 then 0x80001386399325bab5917aa5272e137c1f5 else 0)) else (if j < 406 then (if j = 402 then 0x8000127e4fa70a1c6abc6257f8ca4d92e2d else 0) else (if j < 407 then (if j = 406 then 0x803ff96e18bb01bd852563ede70dad532d8 else 0) else (if j = 407 then 0x8032f87ea899a7896801682b33baa569a74 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 8 orth unbiased (8 + (384 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 8 pass both released edge tests. -/
theorem checked : Rows 8 9 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row008

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
