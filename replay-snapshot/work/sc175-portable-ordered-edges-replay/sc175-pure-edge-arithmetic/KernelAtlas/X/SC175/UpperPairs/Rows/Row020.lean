import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row020
private def orth (j : Nat) : Nat := (if j < 183 then (if j < 125 then (if j < 60 then (if j < 33 then (if j < 30 then (if j = 29 then 0x900012ef494cf5c661d47535b483834890b else 0) else (if j = 30 then 0xfff9722dc03c7ab487f98d11c343da22f7c else 0)) else (if j < 42 then (if j = 33 then 0xcbf92ffce35536848541e897c4cbb94f0bb else 0) else (if j = 42 then 0x8ec2418f824a357799b45876c377ff46d3c else 0))) else (if j < 96 then (if j < 79 then (if j = 60 then 0xe7ba11f16b7df7d4fb66490f2577c9317ff else 0) else (if j = 79 then 0x80bfff3ce3e5d0a4fd6ffc12ce616d4e8a5 else 0)) else (if j < 103 then (if j = 96 then 0xfeb22091a44df995e7ef6a9064a3ff157d4 else 0) else (if j < 115 then (if j = 103 then 0x91bfff293449156de50ee7883615ccd3d40 else 0) else (if j = 115 then 0x3c49900780edc8c931f071799d7981420bb else 0))))) else (if j < 132 then (if j < 130 then (if j < 126 then (if j = 125 then 0xeb34c1c16377b8c463ab5293543bff2dbbf else 0) else (if j = 126 then 0xe2744ffd1644b6c628e3e48dd4e3d74157d else 0)) else (if j < 131 then (if j = 130 then 0xccf50ffd1d4e34149147d712348bea53528 else 0) else (if j = 131 then 0x7f3d6ef0dfec4f54859effd1ee3d6e55c90 else 0))) else (if j < 139 then (if j < 134 then (if j = 132 then 0x6ac01247354477483da651fb3483a85acd1 else 0) else (if j = 134 then 0x788140077f65b606d9d55a7bb2dbd4614ce else 0)) else (if j < 152 then (if j = 139 then 0x833fffb901fb50e49cefee0feeae174cc55 else 0) else (if j < 181 then (if j = 152 then 0x7bff1fc16a418dde293be19094456dffcf4 else 0) else (if j = 181 then 0x81bfff54f34b931e0d57d90c84c5fdeb4f9 else 0)))))) else (if j < 256 then (if j < 217 then (if j < 194 then (if j < 189 then (if j = 183 then 0xd2b2dffd2f4570e5fd2fc291d4dbfd48d83 else 0) else (if j = 189 then 0x7a3fffdce1ee9284dd0fde14befded44081 else 0)) else (if j < 196 then (if j = 194 then 0x867fff559332110ead16f90a864147ec8eb else 0) else (if j = 196 then 0x650230477a543668859e3d3d8357ff620d7 else 0))) else (if j < 240 then (if j < 221 then (if j = 217 then 0xdab20ffd2e3df575bd16dd114567e940535 else 0) else (if j = 221 then 0x8fffff65a742d4ad34dde5cca58d4ce2568 else 0)) else (if j < 253 then (if j = 240 then 0xd577affcf24ff894b11bf74fa477aa54511 else 0) else (if j < 254 then (if j = 253 then 0x80bfffcce2e9cdc4c975f3d1ffad543a8e9 else 0) else (if j = 254 then 0xfff95169d840b9c65b9a8349c53b9f253d6 else 0))))) else (if j < 341 then (if j < 296 then (if j < 264 then (if j = 256 then 0x873fffa1414355ada507d18a050dd7e915c else 0) else (if j = 264 then 0xa1c0132b7435f6b70dbd68f3146fdd34163 else 0)) else (if j < 313 then (if j = 296 then 0xccb3dffcfa52f2b55d39c7182497f84a11d else 0) else (if j < 328 then (if j = 313 then 0xe1b4bffd343979e554f4fd4c35a3af43d23 else 0) else (if j = 328 then 0xd5f59f8cfd4afa14d51fffd2b59785494c8 else 0)))) else (if j < 369 then (if j < 349 then (if j = 341 then 0x86bfffb5b53a902e24e9eb4f64ed13fa526 else 0) else (if j = 349 then 0x89bfffb95b3b12ee6105e5c71571dfe8d19 else 0)) else (if j < 396 then (if j = 369 then 0x797fffa8c8f692e47529ec54edf60959018 else 0) else (if j < 404 then (if j = 396 then 0x8b3fffe107fa0a74a549fc0dff5190410c9 else 0) else (if j = 404 then 0xea3aeffcbe3abdd51936ff1145c7f82b8d9 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 405 then (if j < 393 then (if j = 349 then 0x8000170a9b8319361a7e8a668939a8689d7 else 0) else (if j = 393 then 0x803f27cf463d34b41d80a03ff84cd1678ff else 0)) else (if j < 406 then (if j = 405 then 0x80380005b5c524b6b33fa2598bc4bcb2569 else 0) else (if j = 406 then 0x803b18c1dcb6801ca1f084ef77226c5f546 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 20 orth unbiased (20 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 4 (fun d => checkPair 20 orth unbiased (20 + (384 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 20 pass both released edge tests. -/
theorem checked : Rows 20 21 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 4)] (by decide +kernel)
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
end Row020

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
