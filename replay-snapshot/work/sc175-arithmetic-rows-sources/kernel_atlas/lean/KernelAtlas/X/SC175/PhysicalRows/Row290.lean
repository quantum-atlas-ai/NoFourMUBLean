import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row290

private def orth (j : Nat) : Nat := (if j < 178 then (if j < 100 then (if j < 46 then (if j < 7 then (if j < 6 then (if j = 4 then 0x8e41157d01f9d463ef7740d44d9501553ff else 0) else (if j = 6 then 0x63c01e8534e89f73c0a2f64eaf550b5bcef else 0)) else (if j < 12 then (if j = 7 then 0x90c017654052b5c3576b289d15df2463765 else 0) else (if j = 12 then 0x5d401d34bbe4e763dcf6ee959f651960879 else 0))) else (if j < 80 then (if j < 72 then (if j = 46 then 0xbfc27ad54a3d31e2d33a4b1d0117545b7ff else 0) else (if j = 72 then 0x2e368570c9de143ffd20590b6d74d6da64a else 0)) else (if j < 94 then (if j = 80 then 0x75c0153932ead4843b804ad13e95195db8e else 0) else (if j = 94 then 0x1b3165392ee452affcca4f4eaf8cc3e659a else 0)))) else (if j < 118 then (if j < 105 then (if j < 104 then (if j = 100 then 0x8ac01648c8f2d9432f7c3bd8be689f677b1 else 0) else (if j = 104 then 0x183474e13beacc2ffd225907de692dde9df else 0)) else (if j < 111 then (if j = 105 then 0xcf796487ff4298e3377b37b3e9c5552f363 else 0) else (if j = 111 then 0x7bc0153511eb17b3a39450534fd8b06235d else 0))) else (if j < 145 then (if j < 141 then (if j = 118 then 0x75001cf0eee2df24713dd997de04d76592e else 0) else (if j = 141 then 0xb7030979861d31b48f6a6ad241ab9a4b7ff else 0)) else (if j < 151 then (if j = 145 then 0x76c01e94f8e9da43713cd593ce9450721b0 else 0) else (if j = 151 then 0x16f694c52cea120ffcdc4bcf0e58c6fad9a else 0))))) else (if j < 265 then (if j < 211 then (if j < 197 then (if j < 184 then (if j = 178 then 0xa54017714d26b974778a3f96d49b9a413d1 else 0) else (if j = 184 then 0xed364367ff2858d4ffbc38fb067ce83bbf9 else 0)) else (if j < 203 then (if j = 197 then 0xe5b2439f98399916e352423654695d477ff else 0) else (if j = 203 then 0x9b0014e4fbf89544737b52959ea0bc4fbbb else 0))) else (if j < 225 then (if j < 222 then (if j = 211 then 0xda3b7527ff2ad9f3539a2efcf830da47772 else 0) else (if j = 222 then 0xe735d2c3ff4415259f8744b3b6c9a522fd1 else 0)) else (if j < 236 then (if j = 225 then 0x7e001d4141e7daa4fce8eb931dad304b559 else 0) else (if j = 236 then 0x8a8016a98d357404af894d9155f37f53b6d else 0)))) else (if j < 271 then (if j < 268 then (if j < 267 then (if j = 265 then 0x77c0163cf9f09713337935d50df0fc67fc3 else 0) else (if j = 267 then 0xaf82587d7d403363635635dcb4270155bff else 0)) else (if j < 270 then (if j = 268 then 0x13b0246d86e00fafd4f061cc7ffcd8e6542 else 0) else (if j = 270 then 0x5b822d38d7de6404590dd454dffcc76e4e3 else 0))) else (if j < 304 then (if j < 297 then (if j = 271 then 0x307604a4f1ddd0bffd666d45accd28cb26a else 0) else (if j = 297 then 0x23b384212be3910ffd2f6c063eacf0cee17 else 0)) else (if j < 359 then (if j = 304 then 0x80001e0157dc55c4a134e0521cd0da621c9 else 0) else (if j = 359 then 0x2578f5d4b4eb14effcdf3a0f6d84d5ed238 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 353 then (if j < 297 then (if j < 265 then (if j = 239 then 0x8000182dcf60d17afecc66e749852cb199e else 0) else (if j = 265 then 0x80001a46695e200715c986a60751bd99d8f else 0)) else (if j < 330 then (if j = 297 then 0x800016ba878429048a0979abd721bf86dba else 0) else (if j = 330 then 0x800019adb39554f8e20684de87f9cea719c else 0))) else (if j < 359 then (if j < 354 then (if j = 353 then 0x8000185e86a398d8293e7de579b957a016d else 0) else (if j = 354 then 0x8000167db3ab1ca77a5976644a256ea3d5d else 0)) else (if j < 379 then (if j = 359 then 0x80001a99d06266b7fd9581279799c7875ba else 0) else (if j < 406 then (if j = 379 then 0x803ff8663976a5da60df4de74f1090c40f1 else 0) else (if j = 406 then 0x803f1956bb99401cb55d326e7914d0b765e else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 290 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 290 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 290 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 290 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 290 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 290 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 290 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 290 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 290 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 290 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 290 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 290 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 290 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 290 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 290 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 290 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 290 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 290 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 290 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 290 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 290 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 290 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 290 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 290 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 290 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 290 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 290. -/
theorem checked : Rows 290 291 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row290

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
